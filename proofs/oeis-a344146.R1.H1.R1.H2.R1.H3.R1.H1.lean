import OMAReductions.R_oeis_a344146_R1_H1_R1_H2_R1_H3_R1

namespace A344146ShortQuotients
open Polynomial

private def bitCoeff (b : Bool) : ZMod 2 := if b then 1 else 0

noncomputable def poly (k : ℕ) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range (k.log2 + 1), monomial i (bitCoeff (k.testBit i))

private theorem coeff_poly (k i : ℕ) :
    (poly k).coeff i = bitCoeff (k.testBit i) := by
  classical
  simp only [poly, finsetSum_coeff, coeff_monomial]
  by_cases hi : i < k.log2 + 1
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro h
      exact (h (Finset.mem_range.mpr hi)).elim
  · rw [Finset.sum_eq_zero]
    · have hk : k < 2 ^ i := by
        by_cases h : k = 0
        · simp [h]
        exact lt_of_lt_of_le ((Nat.log2_eq_iff h).1 rfl).2
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
      simp [Nat.testBit_lt_two_pow hk, bitCoeff]
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      simp [show j ≠ i by omega]

private theorem poly_xor (a b : ℕ) : poly (a ^^^ b) = poly a + poly b := by
  ext i
  simp only [coeff_add, coeff_poly, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> decide

private theorem poly_shift (a k : ℕ) : poly (a <<< k) = X ^ k * poly a := by
  ext i
  simp only [coeff_poly, Nat.testBit_shiftLeft, coeff_X_pow_mul', ge_iff_le]
  by_cases h : k ≤ i <;> simp [h, bitCoeff]

private theorem poly_split (a k : ℕ) :
    poly a = poly (a % 2 ^ k) + X ^ k * poly (a >>> k) := by
  ext i
  simp only [coeff_add, coeff_poly, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    coeff_X_pow_mul']
  by_cases h : k ≤ i
  · have he : k + (i - k) = i := by omega
    simp [h, Nat.not_lt.mpr h, he, bitCoeff]
  · simp [h, Nat.lt_of_not_ge h, bitCoeff]

theorem poly_two : poly 2 = X := by
  ext i
  rw [coeff_poly, coeff_X]
  have hb : (2 : ℕ).testBit i = decide (1 = i) := by simpa only [pow_one] using (Nat.testBit_two_pow (n := 1) (m := i))
  rw [hb]
  by_cases h : i = 1 <;> simp [bitCoeff, h, eq_comm]

private theorem poly_zero : poly 0 = 0 := by
  ext i
  simp [coeff_poly, bitCoeff]

private theorem poly_one : poly 1 = 1 := by
  ext i
  rw [coeff_poly, coeff_one]
  have hbit : (1 : ℕ).testBit i = decide (0 = i) := by
    simpa only [pow_zero] using (Nat.testBit_two_pow (n := 0) (m := i))
  rw [hbit]
  by_cases hi : i = 0
  · simp [bitCoeff, hi]
  · simp [bitCoeff, hi, Ne.symm hi]

noncomputable def penta (n a b c : ℕ) : (ZMod 2)[X] :=
  X ^ n + X ^ a + X ^ b + X ^ c + 1

private theorem coprime_of_one {a b : ℕ} (h : a=1 ∨ b=1) :
    IsCoprime (poly a) (poly b) := by
  rcases h with rfl | rfl
  · rw [poly_one]
    exact ⟨1, 0, by ring⟩
  · rw [poly_one]
    exact ⟨0, 1, by ring⟩

private theorem poly_even {a : ℕ} (ha : a % 2 = 0) :
    poly a = X * poly (a >>> 1) := by
  simpa only [pow_one, ha, poly_zero, zero_add] using poly_split a 1

private theorem coprime_X_of_odd {a : ℕ} (ha : a % 2 ≠ 0) : IsCoprime X (poly a) := by
  have hmod : a % 2 = 1 := by omega
  have h : poly a = (1 : (ZMod 2)[X]) + X * poly (a >>> 1) := by
    simpa only [pow_one, hmod, poly_one] using poly_split a 1
  refine ⟨-(poly (a >>> 1)), 1, ?_⟩
  rw [h]
  ring

private theorem coprime_even_left {a b : ℕ} (ha : a % 2 = 0) (hb : b % 2 ≠ 0)
    (h : IsCoprime (poly (a >>> 1)) (poly b)) : IsCoprime (poly a) (poly b) := by
  rw [poly_even ha]
  exact (coprime_X_of_odd hb).mul_left h

private theorem coprime_odd_xor_left {a b : ℕ} (ha : a % 2 ≠ 0) (hb : b % 2 ≠ 0)
    (h : IsCoprime (poly ((a ^^^ b) >>> 1)) (poly b)) : IsCoprime (poly a) (poly b) := by
  have hxor : (a ^^^ b) % 2 = 0 := by
    rw [Nat.xor_mod_two_eq, Nat.add_mod, show a % 2 = 1 by omega, show b % 2 = 1 by omega]
  have hc := coprime_even_left hxor hb h
  rw [poly_xor] at hc
  exact IsCoprime.of_add_mul_right_left (z := 1) (by simpa only [one_mul] using hc)

/-- One coprimality-preserving reduction on a pair of binary coefficient words. -/
private def steinStep : ℕ × ℕ → ℕ × ℕ
  | (a, b) =>
    if a &&& 1 = 0 then
      if b &&& 1 = 0 then (a, b) else (a >>> 1, b)
    else if b &&& 1 = 0 then (a, b >>> 1)
    else if b ≤ a then ((a ^^^ b) >>> 1, b)
    else (a, (b ^^^ a) >>> 1)

private def steinRun : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, s => s
  | k + 1, s => steinRun k (steinStep s)

private def WordCoprime (s : ℕ × ℕ) : Prop := IsCoprime (poly s.1) (poly s.2)

private theorem wordCoprime_of_one {s : ℕ × ℕ} (h : s.1 = 1 ∨ s.2 = 1) : WordCoprime s :=
  coprime_of_one h

private theorem lowBit_eq_mod (a : ℕ) : a &&& 1 = a % 2 := by
  simpa only [pow_one, show (2 : ℕ) - 1 = 1 from rfl] using Nat.and_two_pow_sub_one_eq_mod a 1

private theorem steinStep_sound {s : ℕ × ℕ} (h : WordCoprime (steinStep s)) : WordCoprime s := by
  rcases s with ⟨a, b⟩
  change IsCoprime (poly a) (poly b)
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · simpa only [WordCoprime, steinStep, lowBit_eq_mod, if_pos ha, if_pos hb] using h
  · have hh : IsCoprime (poly (a >>> 1)) (poly b) := by
      simpa only [WordCoprime, steinStep, lowBit_eq_mod, if_pos ha, if_neg hb] using h
    exact coprime_even_left ha hb hh
  · have hh : IsCoprime (poly a) (poly (b >>> 1)) := by
      simpa only [WordCoprime, steinStep, lowBit_eq_mod, if_neg ha, if_pos hb] using h
    exact (coprime_even_left hb ha hh.symm).symm
  · by_cases horder : b ≤ a
    · have hh : IsCoprime (poly ((a ^^^ b) >>> 1)) (poly b) := by
        simpa only [WordCoprime, steinStep, lowBit_eq_mod, if_neg ha, if_neg hb, if_pos horder] using h
      exact coprime_odd_xor_left ha hb hh
    · have hh : IsCoprime (poly a) (poly ((b ^^^ a) >>> 1)) := by
        simpa only [WordCoprime, steinStep, lowBit_eq_mod, if_neg ha, if_neg hb, if_neg horder] using h
      exact (coprime_odd_xor_left hb ha hh.symm).symm

theorem steinRun_sound {k : ℕ} {s t : ℕ × ℕ} (h : steinRun k s = t) (ht : WordCoprime t) :
    WordCoprime s := by
  induction k generalizing s with
  | zero => exact (show s = t from h).symm ▸ ht
  | succ k ih => exact steinStep_sound (ih (show steinRun k (steinStep s) = t from h))

/-- Test the unit coordinate of the computed Stein state. -/
def coprimeBits (fuel a b : ℕ) : Bool :=
  let s := steinRun fuel (a, b)
  (s.1 == 1) || (s.2 == 1)

theorem coprimeBits_sound {fuel a b : ℕ} (h : coprimeBits fuel a b = true) :
    IsCoprime (poly a) (poly b) := by
  let s := steinRun fuel (a, b)
  change ((s.1 == 1) || (s.2 == 1)) = true at h
  have hone : s.1 = 1 ∨ s.2 = 1 := by
    rcases Bool.or_eq_true_iff.mp h with ha | hb
    · exact Or.inl (beq_iff_eq.mp ha)
    · exact Or.inr (beq_iff_eq.mp hb)
  exact steinRun_sound (k := fuel) (s := (a, b)) (t := s) rfl
    (wordCoprime_of_one hone)

/-- Binary coefficient word of the pentanomial, expressed with XOR for all exponents. -/
def pentaBits (n a b c : ℕ) : ℕ :=
  (1 <<< n) ^^^ (1 <<< a) ^^^ (1 <<< b) ^^^ (1 <<< c) ^^^ 1

private theorem poly_pentaBits (n a b c : ℕ) : poly (pentaBits n a b c) = penta n a b c := by
  simp only [pentaBits, penta, poly_xor, poly_shift, poly_one, mul_one]

private def directWord (j : ℕ) : ℕ := (1 <<< (2 ^ j)) ^^^ 2

private theorem directWord_poly (j : ℕ) :
    poly (directWord j) = X ^ (2 ^ j) - X := by
  rw [directWord, poly_xor, poly_shift, poly_one, mul_one, poly_two]
  have h : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
  linear_combination h * X

/-- A positive exponent may be reduced with period m after the first power. -/
private def shortExp (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | e+1 => e % m + 1

private theorem periodic_power {R : Type*} [Monoid R] {x : R} {m : ℕ}
    (hm : 0 < m) (hcycle : x^(m+1) = x) (k : ℕ) :
    x^(k+1) = x^(k % m + 1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k < m
    · rw [Nat.mod_eq_of_lt small]
    · have hmk : m ≤ k := by omega
      calc
        x^(k+1) = x^(k-m) * x^(m+1) := by rw [← pow_add]; congr 1; omega
        _ = x^((k-m)+1) := by rw [hcycle, pow_succ]
        _ = x^((k-m)%m+1) := ih (k-m) (by omega)
        _ = x^(k%m+1) := by rw [← Nat.mod_eq_sub_mod hmk]

private def shortCheck (n a b c j : ℕ) : Bool :=
  let m := 2^j-1
  coprimeBits (2*2^j+3)
    (pentaBits (shortExp m n) (shortExp m a) (shortExp m b) (shortExp m c))
    (directWord j)

private theorem shortCheck_sound {n a b c j : ℕ} (hj : 0 < j)
    (h : shortCheck n a b c j = true) :
    IsCoprime (penta n a b c) (X^(2^j)-X) := by
  let m : ℕ := 2^j-1
  have htwo : 2 ≤ (2:ℕ)^j := by
    exact (by decide : 2 ≤ (2:ℕ)^1).trans (Nat.pow_le_pow_right (by decide) hj)
  have hm : 0 < m := by dsimp [m]; omega
  have hpow : m+1 = 2^j := by dsimp [m]; omega
  let G : (ZMod 2)[X] := X^(2^j)-X
  let φ := AdjoinRoot.mk G
  let f := penta n a b c
  let r := penta (shortExp m n) (shortExp m a) (shortExp m b) (shortExp m c)
  have hz : φ (X^(2^j)-X) = 0 := AdjoinRoot.mk_self
  rw [map_sub, map_pow, sub_eq_zero] at hz
  have hcycle : (φ X)^(m+1) = φ X := by rw [hpow]; exact hz
  have he (k : ℕ) : φ (X^k) = φ (X^(shortExp m k)) := by
    simp only [map_pow]
    cases k with
    | zero => rfl
    | succ k => exact periodic_power hm hcycle k
  have hmaps : φ f = φ r := by
    dsimp only [f,r,penta]
    simp only [map_add, he n, he a, he b, he c]
  obtain ⟨w, hw⟩ := (AdjoinRoot.mk_eq_mk (f := G)).mp hmaps
  have hr : r = f + G*(-w) := by linear_combination -hw
  have hc := coprimeBits_sound h
  rw [poly_pentaBits, directWord_poly] at hc
  change IsCoprime r G at hc
  rw [hr] at hc
  exact hc.symm.of_add_mul_left_right.symm

open OMA.R_oeis_a344146_R1_H1_R1 (packedWitness)

private def rowShort (bits n j : ℕ) : Bool :=
  let row := bits >>> (18 * (n-4))
  if j ∣ n ∧ j < n then shortCheck n (row % 64) ((row >>> 6) % 64) ((row >>> 12) % 64) j
  else true

private def window (bits start count : ℕ) : Bool :=
  (List.range' start count).all fun n => (List.range' 1 8).all (rowShort bits n)

private theorem window_at {bits start count n j : ℕ}
    (h : window bits start count = true) (hn : start ≤ n ∧ n < start + count)
    (hj : 1 ≤ j ∧ j ≤ 8) (hdvd : j ∣ n) (hlt : j < n) :
    let row := bits >>> (18*(n-4))
    IsCoprime (penta n (row%64) ((row>>>6)%64) ((row>>>12)%64)) (X^(2^j)-X) := by
  have ha := List.all_eq_true.mp h n (List.mem_range'_1.mpr hn)
  have hb := List.all_eq_true.mp ha j (List.mem_range'_1.mpr (by omega))
  simp only [rowShort, if_pos (And.intro hdvd hlt)] at hb
  exact shortCheck_sound (by omega) hb

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private def block4 : {_u : Unit // window packedWitness.choose 4 128 = true} :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private def block132 : {_u : Unit // window packedWitness.choose 132 128 = true} :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private def block260 : {_u : Unit // window packedWitness.choose 260 128 = true} :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private def block388 : {_u : Unit // window packedWitness.choose 388 128 = true} :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private def block516 : {_u : Unit // window packedWitness.choose 516 128 = true} :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private def block644 : {_u : Unit // window packedWitness.choose 644 128 = true} :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private def block772 : {_u : Unit // window packedWitness.choose 772 128 = true} :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private def block900 : {_u : Unit // window packedWitness.choose 900 128 = true} :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private def block1028 : {_u : Unit // window packedWitness.choose 1028 128 = true} :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private def block1156 : {_u : Unit // window packedWitness.choose 1156 128 = true} :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private def block1284 : {_u : Unit // window packedWitness.choose 1284 128 = true} :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private def block1412 : {_u : Unit // window packedWitness.choose 1412 128 = true} :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private def block1540 : {_u : Unit // window packedWitness.choose 1540 128 = true} :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private def block1668 : {_u : Unit // window packedWitness.choose 1668 128 = true} :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private def block1796 : {_u : Unit // window packedWitness.choose 1796 128 = true} :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private def block1924 : {_u : Unit // window packedWitness.choose 1924 128 = true} :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private def block2052 : {_u : Unit // window packedWitness.choose 2052 128 = true} :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private def block2180 : {_u : Unit // window packedWitness.choose 2180 128 = true} :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private def block2308 : {_u : Unit // window packedWitness.choose 2308 128 = true} :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private def block2436 : {_u : Unit // window packedWitness.choose 2436 128 = true} :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private def block2564 : {_u : Unit // window packedWitness.choose 2564 128 = true} :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private def block2692 : {_u : Unit // window packedWitness.choose 2692 128 = true} :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private def block2820 : {_u : Unit // window packedWitness.choose 2820 128 = true} :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private def block2948 : {_u : Unit // window packedWitness.choose 2948 128 = true} :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private def block3076 : {_u : Unit // window packedWitness.choose 3076 128 = true} :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private def block3204 : {_u : Unit // window packedWitness.choose 3204 128 = true} :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private def block3332 : {_u : Unit // window packedWitness.choose 3332 128 = true} :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private def block3460 : {_u : Unit // window packedWitness.choose 3460 128 = true} :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private def block3588 : {_u : Unit // window packedWitness.choose 3588 128 = true} :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private def block3716 : {_u : Unit // window packedWitness.choose 3716 128 = true} :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private def block3844 : {_u : Unit // window packedWitness.choose 3844 128 = true} :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private def block3972 : {_u : Unit // window packedWitness.choose 3972 128 = true} :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private def block4100 : {_u : Unit // window packedWitness.choose 4100 128 = true} :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private def block4228 : {_u : Unit // window packedWitness.choose 4228 128 = true} :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private def block4356 : {_u : Unit // window packedWitness.choose 4356 128 = true} :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private def block4484 : {_u : Unit // window packedWitness.choose 4484 128 = true} :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private def block4612 : {_u : Unit // window packedWitness.choose 4612 128 = true} :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private def block4740 : {_u : Unit // window packedWitness.choose 4740 128 = true} :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private def block4868 : {_u : Unit // window packedWitness.choose 4868 128 = true} :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private def block4996 : {_u : Unit // window packedWitness.choose 4996 5 = true} :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

theorem short_divisors (n j : ℕ) (hn : 4 ≤ n) (hhi : n ≤ 5000)
    (hj : 1 ≤ j) (h8 : j ≤ 8) (hdvd : j ∣ n) (hproper : j < n) :
    let row := packedWitness.choose >>> (18*(n-4))
    IsCoprime (X^n + X^(row%64) + X^((row>>>6)%64) + X^((row>>>12)%64) + 1 : (ZMod 2)[X]) (X^(2^j)-X) := by
  by_cases h2564 : n < 2564
  · by_cases h1284 : n < 1284
    · by_cases h644 : n < 644
      · by_cases h260 : n < 260
        · by_cases h132 : n < 132
          · exact window_at block4.property (by omega) ⟨hj,h8⟩ hdvd hproper
          · exact window_at block132.property (by omega) ⟨hj,h8⟩ hdvd hproper
        · by_cases h388 : n < 388
          · exact window_at block260.property (by omega) ⟨hj,h8⟩ hdvd hproper
          · by_cases h516 : n < 516
            · exact window_at block388.property (by omega) ⟨hj,h8⟩ hdvd hproper
            · exact window_at block516.property (by omega) ⟨hj,h8⟩ hdvd hproper
      · by_cases h900 : n < 900
        · by_cases h772 : n < 772
          · exact window_at block644.property (by omega) ⟨hj,h8⟩ hdvd hproper
          · exact window_at block772.property (by omega) ⟨hj,h8⟩ hdvd hproper
        · by_cases h1028 : n < 1028
          · exact window_at block900.property (by omega) ⟨hj,h8⟩ hdvd hproper
          · by_cases h1156 : n < 1156
            · exact window_at block1028.property (by omega) ⟨hj,h8⟩ hdvd hproper
            · exact window_at block1156.property (by omega) ⟨hj,h8⟩ hdvd hproper
    · by_cases h1924 : n < 1924
      · by_cases h1540 : n < 1540
        · by_cases h1412 : n < 1412
          · exact window_at block1284.property (by omega) ⟨hj,h8⟩ hdvd hproper
          · exact window_at block1412.property (by omega) ⟨hj,h8⟩ hdvd hproper
        · by_cases h1668 : n < 1668
          · exact window_at block1540.property (by omega) ⟨hj,h8⟩ hdvd hproper
          · by_cases h1796 : n < 1796
            · exact window_at block1668.property (by omega) ⟨hj,h8⟩ hdvd hproper
            · exact window_at block1796.property (by omega) ⟨hj,h8⟩ hdvd hproper
      · by_cases h2180 : n < 2180
        · by_cases h2052 : n < 2052
          · exact window_at block1924.property (by omega) ⟨hj,h8⟩ hdvd hproper
          · exact window_at block2052.property (by omega) ⟨hj,h8⟩ hdvd hproper
        · by_cases h2308 : n < 2308
          · exact window_at block2180.property (by omega) ⟨hj,h8⟩ hdvd hproper
          · by_cases h2436 : n < 2436
            · exact window_at block2308.property (by omega) ⟨hj,h8⟩ hdvd hproper
            · exact window_at block2436.property (by omega) ⟨hj,h8⟩ hdvd hproper
  · by_cases h3844 : n < 3844
    · by_cases h3204 : n < 3204
      · by_cases h2820 : n < 2820
        · by_cases h2692 : n < 2692
          · exact window_at block2564.property (by omega) ⟨hj,h8⟩ hdvd hproper
          · exact window_at block2692.property (by omega) ⟨hj,h8⟩ hdvd hproper
        · by_cases h2948 : n < 2948
          · exact window_at block2820.property (by omega) ⟨hj,h8⟩ hdvd hproper
          · by_cases h3076 : n < 3076
            · exact window_at block2948.property (by omega) ⟨hj,h8⟩ hdvd hproper
            · exact window_at block3076.property (by omega) ⟨hj,h8⟩ hdvd hproper
      · by_cases h3460 : n < 3460
        · by_cases h3332 : n < 3332
          · exact window_at block3204.property (by omega) ⟨hj,h8⟩ hdvd hproper
          · exact window_at block3332.property (by omega) ⟨hj,h8⟩ hdvd hproper
        · by_cases h3588 : n < 3588
          · exact window_at block3460.property (by omega) ⟨hj,h8⟩ hdvd hproper
          · by_cases h3716 : n < 3716
            · exact window_at block3588.property (by omega) ⟨hj,h8⟩ hdvd hproper
            · exact window_at block3716.property (by omega) ⟨hj,h8⟩ hdvd hproper
    · by_cases h4484 : n < 4484
      · by_cases h4100 : n < 4100
        · by_cases h3972 : n < 3972
          · exact window_at block3844.property (by omega) ⟨hj,h8⟩ hdvd hproper
          · exact window_at block3972.property (by omega) ⟨hj,h8⟩ hdvd hproper
        · by_cases h4228 : n < 4228
          · exact window_at block4100.property (by omega) ⟨hj,h8⟩ hdvd hproper
          · by_cases h4356 : n < 4356
            · exact window_at block4228.property (by omega) ⟨hj,h8⟩ hdvd hproper
            · exact window_at block4356.property (by omega) ⟨hj,h8⟩ hdvd hproper
      · by_cases h4740 : n < 4740
        · by_cases h4612 : n < 4612
          · exact window_at block4484.property (by omega) ⟨hj,h8⟩ hdvd hproper
          · exact window_at block4612.property (by omega) ⟨hj,h8⟩ hdvd hproper
        · by_cases h4868 : n < 4868
          · exact window_at block4740.property (by omega) ⟨hj,h8⟩ hdvd hproper
          · by_cases h4996 : n < 4996
            · exact window_at block4868.property (by omega) ⟨hj,h8⟩ hdvd hproper
            · exact window_at block4996.property (by omega) ⟨hj,h8⟩ hdvd hproper

theorem short_quotient_H2 (n q : ℕ) (hn : 4 ≤ n) (hhi : n ≤ 5000)
    (hq : q.Prime) (hdvd : q ∣ n) (h8 : n/q ≤ 8) :
    let row := packedWitness.choose >>> (18*(n-4))
    IsCoprime (X^n + X^(row%64) + X^((row>>>6)%64) + X^((row>>>12)%64) + 1 : (ZMod 2)[X]) (X^(2^(n/q))-X) := by
  have hn0 : 0 < n := by omega
  exact short_divisors n (n/q) hn hhi (Nat.div_pos (Nat.le_of_dvd hn0 hdvd) hq.pos)
    h8 (Nat.div_dvd_of_dvd hdvd) (Nat.div_lt_self hn0 hq.one_lt)

end A344146ShortQuotients

theorem OMA.solution : OMA.R_oeis_a344146_R1_H1_R1_H2_R1_H3_R1.H1 := A344146ShortQuotients.short_divisors
