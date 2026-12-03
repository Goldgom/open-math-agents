import OMAReductions.R_oeis_a344146_R1_H1_R1_H2_R1_H2_R1

namespace A344146H2SmallRows

/-- Carryless multiplication by the low bits of the second argument. -/
def digitMul (a : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, b =>
    (if b.testBit 0 then a else 0) ^^^ (digitMul a k (b >>> 1) <<< 1)

/-- A fixed-length radix-16 carryless product. -/
def clmul (a : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, b =>
    digitMul a 4 (b % 16) ^^^ (clmul a k (b >>> 4) <<< 4)

/-- Carryless multiplication by the pentanomial with these exponents. -/
def pentaMul (n a b c x : Nat) : Nat :=
  (x <<< n) ^^^ (x <<< a) ^^^ (x <<< b) ^^^ (x <<< c) ^^^ x

def bezoutValue (fuel n a b c r s t : Nat) : Nat :=
  pentaMul n a b c s ^^^ clmul r fuel t

end A344146H2SmallRows

namespace A344146H2SmallRows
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

private theorem poly_low_bit (a b : ℕ) :
    poly (if b.testBit 0 then a else 0) = poly a * poly (b % 2) := by
  rw [Nat.testBit_zero]
  by_cases h : b % 2 = 1
  · simp [h, poly_one]
  · have hzero : b % 2 = 0 := by omega
    simp [hzero, poly_zero]

theorem poly_digitMul (a : ℕ) {k b : ℕ} (hb : b < 2 ^ k) :
    poly (digitMul a k b) = poly a * poly b := by
  induction k generalizing b with
  | zero =>
    have hzero : b = 0 := by simpa using hb
    simp [digitMul, hzero, poly_zero]
  | succ k ih =>
    have high : b >>> 1 < 2 ^ k := by
      rwa [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]
    rw [digitMul, poly_xor, poly_shift, ih high, poly_low_bit,
      poly_split b 1, pow_one, pow_one]
    ring

theorem poly_clmul (a : ℕ) {k b : ℕ} (hb : b < 2 ^ (4 * k)) :
    poly (clmul a k b) = poly a * poly b := by
  induction k generalizing b with
  | zero =>
    have hzero : b = 0 := by simpa using hb
    simp [clmul, hzero, poly_zero]
  | succ k ih =>
    have high : b >>> 4 < 2 ^ (4 * k) := by
      rwa [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
        ← Nat.mul_succ]
    have low : b % 16 < 2 ^ 4 := Nat.mod_lt _ (by decide)
    rw [clmul, poly_xor, poly_shift, poly_digitMul a low, ih high, poly_split b 4]
    ring

noncomputable def penta (n a b c : ℕ) : (ZMod 2)[X] :=
  X ^ n + X ^ a + X ^ b + X ^ c + 1

theorem poly_pentaMul (n a b c x : ℕ) :
    poly (pentaMul n a b c x) = penta n a b c * poly x := by
  simp only [pentaMul, penta, poly_xor, poly_shift]
  ring

/-- A carryless Bézout identity proves coprimality over GF(2). -/
theorem bezout_coprime {fuel n a b c r s t : ℕ} (ht : t < 2 ^ (4 * fuel))
    (hw : bezoutValue fuel n a b c r s t = 1) : IsCoprime (penta n a b c) (poly r) := by
  refine ⟨poly s, poly t, ?_⟩
  have h := congrArg poly hw
  rw [bezoutValue, poly_xor, poly_pentaMul, poly_clmul r ht, poly_one] at h
  simpa only [mul_comm] using h

end A344146H2SmallRows

namespace A344146H2SmallRows

open Polynomial
open OMA.R_oeis_a344146_R1_H1_R1 (packedWitness)

private def directWord (j : ℕ) : ℕ := (1 <<< (2 ^ j)) ^^^ 2

private theorem directWord_poly (j : ℕ) :
    poly (directWord j) = X ^ (2 ^ j) - X := by
  rw [directWord, poly_xor, poly_shift, poly_one, mul_one, poly_two]
  have h : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
  linear_combination h * X

private def checkPair (n a b c j s t : ℕ) : Bool :=
  let fuel := (n + 3) / 4
  decide (t < 2 ^ (4 * fuel) ∧ bezoutValue fuel n a b c (directWord j) s t = 1)

private theorem checkPair_sound {n a b c j s t : ℕ}
    (h : checkPair n a b c j s t = true) :
    IsCoprime (penta n a b c) (X ^ (2 ^ j) - X) := by
  unfold checkPair at h
  obtain ⟨ht, hw⟩ := of_decide_eq_true h
  rw [← directWord_poly]
  exact bezout_coprime ht hw

private def checkSchedule (n a b c : ℕ) : List ℕ → List (ℕ × ℕ) → Bool
  | [], [] => true
  | j :: js, (s, t) :: certificates =>
      checkPair n a b c j s t && checkSchedule n a b c js certificates
  | _, _ => false

private theorem checkSchedule_sound {n a b c : ℕ} {js : List ℕ}
    {certificates : List (ℕ × ℕ)} (h : checkSchedule n a b c js certificates = true)
    (j : ℕ) (hj : j ∈ js) : IsCoprime (penta n a b c) (X ^ (2 ^ j) - X) := by
  induction js generalizing certificates with
  | nil => simp at hj
  | cons k rest ih =>
    cases certificates with
    | nil => simp [checkSchedule] at h
    | cons cert more =>
      obtain ⟨s, t⟩ := cert
      have hand : (checkPair n a b c k s t && checkSchedule n a b c rest more) = true := h
      obtain ⟨hfirst, ht⟩ := Bool.and_eq_true_iff.mp hand
      rcases List.mem_cons.mp hj with rfl | hj'
      · exact checkPair_sound hfirst
      · exact ih ht hj'

private def schedule (n : ℕ) : List ℕ :=
  (n.primeFactorsList.eraseDups.reverse).map (n / ·)

private theorem schedule_has_prime {n q : ℕ} (hn : n ≠ 0)
    (hq : q.Prime) (hdiv : q ∣ n) : n / q ∈ schedule n := by
  unfold schedule
  exact List.mem_map.mpr ⟨q, List.mem_reverse.mpr
    (List.mem_eraseDups.mpr ((Nat.mem_primeFactorsList_iff_dvd hn hq).mpr hdiv)), rfl⟩

private def rowCertificates : ℕ → List (ℕ × ℕ)
  | 4 => [(0xb, 0xc)]
  | 5 => [(0x1, 0xd)]
  | 6 => [(0xb, 0x20), (0x49, 0x17)]
  | 7 => [(0x1, 0x3d)]
  | 8 => [(0x5629, 0x51)]
  | 9 => [(0x6b, 0xd0)]
  | 10 => [(0xb, 0x294), (0xef7de7a3, 0x3b8)]
  | 11 => [(0x1, 0x3f9)]
  | 12 => [(0x1c69, 0x1c7), (0x1a5e2788e349c613, 0x1a4)]
  | 13 => [(0x1, 0xffb)]
  | 14 => [(0xd, 0x3257), (0x7d630375c2204dac384a0f3e3dd04bef, 0x1f54)]
  | 15 => [(0x79, 0x3cff), (0xf2abefdb, 0x7958)]
  | 16 => [(0x79b371203e667d56c79586a26ab8bd1b8c8161a49b5a1c7d48c487f948e8836d, 0x79bf)]
  | 17 => [(0x1, 0xfffd)]
  | 18 => [(0x3c1e8de2077bbec5, 0xf07d), (0xbe623dda4293e7e1d2e7d81302865756539a726244d9d14dc7d66b7b9fc449f530db625b19389a2e20c3be8f7a10c91ad707b1780e5a78321bb74d3b5132a473, 0x2f99c)]
  | 19 => [(0x1, 0x3fff1)]
  | _ => []

private def checkRow (bits n : ℕ) : Bool :=
  let row := bits >>> (18 * (n - 4))
  let a := row % 64
  let b := (row >>> 6) % 64
  let c := (row >>> 12) % 64
  checkSchedule n a b c (schedule n) (rowCertificates n)

private def checkSmallTable (bits : ℕ) : Bool :=
  (List.range 16).all (fun i => checkRow bits (i + 4))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def tableCertificate : {_u : Unit // checkSmallTable packedWitness.choose = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

/-- Every prime-divisor H2 checkpoint of the fixed rows of degrees 4 through 19. -/
theorem rowsThrough19_H2 (n : ℕ) (hlo : 4 ≤ n) (hhi : n ≤ 19) :
    let bits := packedWitness.choose
    let row := bits >>> (18 * (n - 4))
    let a := row % 64
    let b := (row >>> 6) % 64
    let c := (row >>> 12) % 64
    let f := (X ^ n + X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X])
    ∀ q : ℕ, q.Prime → q ∣ n → IsCoprime f (X ^ (2 ^ (n / q)) - X) := by
  have hi : n - 4 ∈ List.range 16 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp tableCertificate.property (n - 4) hi
  rw [Nat.sub_add_cancel hlo] at h
  unfold checkRow at h
  dsimp only
  intro q hq hdiv
  exact checkSchedule_sound h (n / q) (schedule_has_prime (by omega) hq hdiv)

end A344146H2SmallRows

namespace UltraScoutPenta.Coprime
open Polynomial

private def bitCoeff (b : Bool) : ZMod 2 := if b then 1 else 0

private noncomputable def poly (k : ℕ) : (ZMod 2)[X] :=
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

private theorem poly_two : poly 2 = X := by
  ext i
  rw [coeff_poly, coeff_X]
  have hb : (2 : ℕ).testBit i = decide (1 = i) := by simpa only [pow_one] using (Nat.testBit_two_pow (n := 1) (m := i))
  rw [hb]
  by_cases h : i = 1 <;> simp [bitCoeff, h, eq_comm]

private theorem poly_square {a z : ℕ}
    (spread : ∀ i, z.testBit i = (decide (2 ∣ i) && a.testBit (i / 2))) :
    poly z = (poly a) ^ 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← map_frobenius_expand 2, ZMod.frobenius_zmod, Polynomial.map_id]
  ext i
  rw [coeff_expand (by decide), coeff_poly, coeff_poly, spread]
  by_cases h : 2 ∣ i <;> simp [h, bitCoeff]

private noncomputable def penta (n a b c : ℕ) : (ZMod 2)[X] :=
  X ^ n + X ^ a + X ^ b + X ^ c + 1

private def tailMul (a b c z : ℕ) : ℕ :=
  Nat.xor (Nat.xor (Nat.xor z (Nat.shiftLeft z a))
    (Nat.shiftLeft z b)) (Nat.shiftLeft z c)

private theorem poly_tailMul (a b c z : ℕ) :
    poly (tailMul a b c z) =
      (X^a + X^b + X^c + 1) * poly z := by
  change poly (z ^^^ (z <<< a) ^^^ (z <<< b) ^^^ (z <<< c)) = _
  rw [poly_xor, poly_xor, poly_xor, poly_shift, poly_shift, poly_shift]
  ring

private theorem root_power_eq_tail (n a b c : ℕ) :
    AdjoinRoot.mk (penta n a b c) (X^n) =
    AdjoinRoot.mk (penta n a b c) (X^a+X^b+X^c+1) := by
  let g := AdjoinRoot.mk (penta n a b c)
  have h2 : (2 : AdjoinRoot (penta n a b c)) = 0 := by
    have hh := congrArg g (show (2:(ZMod 2)[X]) = 0 from CharTwo.two_eq_zero)
    simpa only [map_ofNat, map_zero] using hh
  let t : (ZMod 2)[X] := X^a+X^b+X^c+1
  have hf : g (X^n+t) = 0 := by
    have he : X^n+t = penta n a b c := by dsimp [t,penta]; ring
    rw [he]
    exact AdjoinRoot.mk_self
  rw [map_add] at hf
  change g (X^n) = g t
  linear_combination hf - h2 * g t

private def hornerLayer (n a b c z upper : ℕ) : ℕ :=
  Nat.xor (Nat.land z (2^n-1)) (tailMul a b c upper)

private theorem quotient_hornerLayer (n a b c z upper : ℕ)
    (hupper : AdjoinRoot.mk (penta n a b c) (poly upper) =
      AdjoinRoot.mk (penta n a b c) (poly (z >>> n))) :
    AdjoinRoot.mk (penta n a b c) (poly (hornerLayer n a b c z upper)) =
      AdjoinRoot.mk (penta n a b c) (poly z) := by
  unfold hornerLayer
  change AdjoinRoot.mk (penta n a b c) (poly ((z &&& (2^n-1)) ^^^ tailMul a b c upper)) = _
  rw [poly_xor, Nat.and_two_pow_sub_one_eq_mod, poly_tailMul, map_add, map_mul,
    hupper, ← root_power_eq_tail n a b c, ← map_mul, ← map_add, ← poly_split]

private def chunkHorner (n a b c : ℕ) : ℕ → ℕ → ℕ
  | 0, z => z
  | k+1, z => hornerLayer n a b c z (chunkHorner n a b c k (z >>> n))

private theorem quotient_chunkHorner (n a b c k z : ℕ) :
    AdjoinRoot.mk (penta n a b c) (poly (chunkHorner n a b c k z)) =
      AdjoinRoot.mk (penta n a b c) (poly z) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [chunkHorner]
    exact quotient_hornerLayer n a b c z _ (ih _)

private theorem poly_quartic {a z : ℕ}
    (spread : ∀ i, z.testBit i = (decide (4 ∣ i) && a.testBit (i / 4))) :
    poly z = (poly a)^4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hs (f : (ZMod 2)[X]) : expand (ZMod 2) 2 f = f^2 := by
    rw [← map_frobenius_expand 2, ZMod.frobenius_zmod, Polynomial.map_id]
  have ht : expand (ZMod 2) 4 (poly a) = expand (ZMod 2) 2 (expand (ZMod 2) 2 (poly a)) := by
    ext i
    have hiff : 4 ∣ i ↔ 2 ∣ i ∧ 2 ∣ i/2 := by omega
    have hdiv : i / 2 / 2 = i / 4 := by omega
    rw [coeff_expand (by decide), coeff_expand (by decide)]
    by_cases he : 2 ∣ i
    · rw [if_pos he, coeff_expand (by decide), hdiv]
      by_cases hf : 2 ∣ i/2
      · simp only [if_pos (hiff.mpr ⟨he, hf⟩), if_pos hf]
      · simp only [if_neg (show ¬ 4 ∣ i from fun h => hf (hiff.mp h).2), if_neg hf]
    · simp only [if_neg (show ¬ 4 ∣ i from fun h => he (hiff.mp h).1), if_neg he]
  have hp : poly z = expand (ZMod 2) 4 (poly a) := by
    ext i
    rw [coeff_expand (by decide), coeff_poly, coeff_poly, spread]
    by_cases h : 4 ∣ i <;> simp [h, bitCoeff]
  rw [hp, ht, hs, hs, ← pow_mul]

private theorem xor_bound {a b m : ℕ} (ha : a < 2^m) (hb : b < 2^m) :
    (a ^^^ b) < 2^m := Nat.xor_lt_two_pow ha hb

private theorem tailMul_lt {a b c z m : ℕ} (hb : b ≤ a) (hc : c ≤ a) (hz : z < 2^m) :
    tailMul a b c z < 2^(m+a) := by
  change (z ^^^ (z <<< a) ^^^ (z <<< b) ^^^ (z <<< c)) < _
  have hle (d : ℕ) (hd : d ≤ a) : z <<< d < 2^(m+a) := by
    rw [Nat.shiftLeft_eq]
    apply lt_of_lt_of_le
    · exact Nat.mul_lt_mul_of_pos_right hz (Nat.two_pow_pos d)
    · rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hz' : z < 2^(m+a) := hz.trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  exact xor_bound (xor_bound (xor_bound hz' (hle a le_rfl)) (hle b hb)) (hle c hc)

private theorem hornerLayer_lt {n a b c z upper m : ℕ}
    (hb : b ≤ a) (hc : c ≤ a) (hz : upper < 2^(n+m)) :
    hornerLayer n a b c z upper < 2^(n+m+a) := by
  change (z &&& (2^n-1)) ^^^ tailMul a b c upper < _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact xor_bound ((Nat.mod_lt z (Nat.two_pow_pos n)).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))) (tailMul_lt hb hc hz)

private theorem chunkHorner_lt {n a b c : ℕ} (hb : b ≤ a) (hc : c ≤ a)
    (k z : ℕ) (hz : z < 2^(n*(k+1))) :
    chunkHorner n a b c k z < 2^(n+k*a) := by
  induction k generalizing z with
  | zero => simpa [chunkHorner] using hz
  | succ k ih =>
    have hshift : z >>> n < 2^(n*(k+1)) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n), ← pow_add]
      rw [Nat.mul_succ] at hz
      exact hz
    rw [chunkHorner, Nat.succ_mul, ← Nat.add_assoc]
    exact hornerLayer_lt hb hc (ih _ hshift)

private def stageValue (x k i : ℕ) : Bool :=
  if i % (4*k) < k then x.testBit (k * (i / (4*k)) + i % k) else false

private theorem stageValue_block (x k q r : ℕ) (hk : 0 < k) (hr : r < 4*k) :
    stageValue x k (4*k*q+r) = if r < k then x.testBit (k*q+r) else false := by
  unfold stageValue
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  split
  next h =>
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero,
      show 4*k*q+r = k*(4*q)+r by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
  next => rfl

private theorem stageValue_step (x k i : ℕ) (hk : 0 < k) :
    ((stageValue x (2*k) i ||
      (decide (3*k ≤ i) && stageValue x (2*k) (i-3*k))) && decide (i%(4*k) < k)) =
      stageValue x k i := by
  set q := i / (4*(2*k))
  set r := i % (4*(2*k))
  have hr : r < 4*(2*k) := Nat.mod_lt _ (by omega)
  have hi : i = 4*(2*k)*q+r := by
    simpa only [Nat.add_comm] using (Nat.mod_add_div i (4*(2*k))).symm
  by_cases hlo : r < 4*k
  · have hid : i = 4*k*(2*q)+r := by rw [hi]; ring
    have hmod : i%(4*k) = r := by rw [hid, Nat.mul_add_mod, Nat.mod_eq_of_lt hlo]
    rw [hmod]
    conv_rhs => rw [hid, stageValue_block x k (2*q) r hk hlo]
    by_cases hhalf : r < k
    · rw [hi, stageValue_block x (2*k) q r (by omega) hr, if_pos (show r < 2*k by omega), if_pos hhalf,
        show decide (r < k) = true from decide_eq_true hhalf, Bool.and_true]
      have hzero : (decide (3*k ≤ 4*(2*k)*q+r) &&
        stageValue x (2*k) (4*(2*k)*q+r-3*k)) = false := by
        cases q with
        | zero => simp [show ¬ 3*k ≤ r by omega]
        | succ q =>
          have hsub : 4*(2*k)*(q+1)+r-3*k = 4*(2*k)*q+(5*k+r) := by
            rw [Nat.mul_succ]
            omega
          rw [hsub, stageValue_block x (2*k) q (5*k+r) (by omega) (by omega)]
          simp [show ¬ 5*k+r < 2*k by omega]
      rw [hzero, Bool.or_false]
      ring_nf
    · simp [hhalf]
  · have hr' : r - 4*k < 4*k := by omega
    have hid : i = 4*k*(2*q+1)+(r-4*k) := by
      rw [hi]
      have hM : 4*k*(2*q+1) = 4*(2*k)*q + 4*k := by ring
      omega
    have hmod : i%(4*k) = r-4*k := by rw [hid, Nat.mul_add_mod, Nat.mod_eq_of_lt hr']
    rw [hmod]
    conv_rhs => rw [hid, stageValue_block x k (2*q+1) (r-4*k) hk hr']
    by_cases hhalf : r - 4*k < k
    · rw [hi, stageValue_block x (2*k) q r (by omega) hr, if_neg (show ¬ r < 2*k by omega), if_pos hhalf,
        show decide (r - 4*k < k) = true from decide_eq_true hhalf, Bool.and_true, Bool.false_or]
      have hle : 3*k ≤ 4*(2*k)*q+r := by omega
      have hsub : 4*(2*k)*q+r-3*k = 4*(2*k)*q+(r-3*k) := by omega
      rw [show decide (3*k ≤ 4*(2*k)*q+r) = true from decide_eq_true hle, Bool.true_and, hsub,
        stageValue_block x (2*k) q (r-3*k) (by omega) (by omega),
        if_pos (show r-3*k < 2*k by omega)]
      congr 1
      have hr'' : r - 3*k = k + (r - 4*k) := by omega
      rw [hr'']
      ring
    · simp [hhalf]


private def stageMask (k : ℕ) : ℕ → ℕ
  | 0 => 2 ^ k - 1
  | t + 1 =>
    let mask := stageMask k t
    mask ||| (mask <<< (4*k*2^t))

private theorem stageMask_bit (k t i : ℕ) (hk : 0 < k) :
    (stageMask k t).testBit i = (decide (i < 4*k*2^t) && decide (i % (4*k) < k)) := by
  induction t generalizing i with
  | zero =>
    simp only [stageMask, Nat.testBit_two_pow_sub_one, pow_zero, mul_one]
    by_cases hi : i < 4*k
    · simp [hi, Nat.mod_eq_of_lt hi]
    · simp [hi, show ¬ i < k by omega]
  | succ t ih =>
    simp only [stageMask, Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le, ih]
    rw [pow_succ, ← Nat.mul_assoc]
    set d := 4*k*2^t
    have hd : i - d < d ↔ i < d*2 := by
      have hp : 0 < d := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
      omega
    by_cases hi : i < d
    · have hle : ¬ d ≤ i := by omega
      have h' : i < d*2 := by omega
      simp [hi, hle, h']
    · have hle : d ≤ i := by omega
      have hm : (i-d) % (4*k) = i % (4*k) := by
        conv_rhs => rw [show i = d + (i-d) by omega]
        simp only [d, Nat.mul_add_mod]
      simp [hi, hle, hd, hm]


private def Stage (width k x z : ℕ) : Prop :=
  ∀ i, z.testBit i = (decide (i < 4*width) && stageValue x k i)

private theorem stage_start {width x : ℕ} (hx : x < 2^width) :
    Stage width width x x := by
  intro i
  by_cases hi : i < width
  · have h2 : i < 4*width := by omega
    simp [h2, stageValue, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt h2,
      Nat.div_eq_of_lt h2, hi]
  · have hz : x.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
    rw [hz]
    by_cases h2 : i < 4*width
    · simp [h2, stageValue, Nat.mod_eq_of_lt h2, hi]
    · simp [h2]

private theorem stage_finish {width x z : ℕ} (hx : x < 2^width)
    (hz : Stage width 1 x z) (i : ℕ) :
    z.testBit i = (decide (4 ∣ i) && x.testBit (i / 4)) := by
  rw [hz i]
  by_cases hi : i < 4*width
  · have hd : i % 4 < 1 ↔ 4 ∣ i := by omega
    simp [hi, stageValue, hd, Nat.mod_one]
  · have hle : width ≤ i/4 := by omega
    have hz : x.testBit (i/4) = false := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) hle))
    simp [hi, hz]

private theorem stage_step {width k t x z mask : ℕ} (hk : 0 < k)
    (hm : mask = stageMask k t) (hw : 4*k*2^t = 4*width)
    (hz : Stage width (2*k) x z) :
    Stage width k x (Nat.land (Nat.lor z (Nat.shiftLeft z (3*k))) mask) := by
  intro i
  change ((z ||| (z <<< (3*k))) &&& mask).testBit i = _
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, hm, stageMask_bit _ _ _ hk, hw]
  by_cases hi : i < 4*width
  · have hj : i-3*k < 4*width := by omega
    rw [hz i, hz (i-3*k)]
    simpa [hi, hj] using stageValue_step x k i hk
  · simp [hi]

private def stages (completed : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | remaining + 1 =>
    let k := 2 ^ remaining
    (3*k, stageMask k (completed + 1)) :: stages (completed + 1) remaining

private def applyStage (z : ℕ) (stage : ℕ × ℕ) : ℕ :=
  let (k, mask) := stage
  (z ||| (z <<< k)) &&& mask

private theorem stages_correct (completed remaining x z : ℕ)
    (hz : Stage (2 ^ (remaining + completed)) (2 ^ remaining) x z) :
    Stage (2 ^ (remaining + completed)) 1 x ((stages completed remaining).foldl applyStage z) := by
  induction remaining generalizing completed z with
  | zero => exact hz
  | succ remaining ih =>
    have he : remaining + 1 + completed = remaining + (completed + 1) := by omega
    have hw : 4 * (2 : ℕ) ^ remaining * 2 ^ (completed + 1) = 4 * 2 ^ (remaining + 1 + completed) := by
      rw [Nat.mul_assoc, ← pow_add, he]
    have hz' : Stage (2 ^ (remaining + 1 + completed)) (2 * 2 ^ remaining) x z := by
      simpa only [pow_succ'] using hz
    have hn := stage_step (t := completed + 1) (mask := stageMask (2 ^ remaining) (completed + 1))
      (by positivity) rfl hw hz'
    simp only [stages, List.foldl_cons, applyStage]
    rw [he] at hn ⊢
    exact ih (completed + 1) _ hn

/-- Spread bits of an input of width `2 ^ logWidth` to positions divisible by four. -/
def spread (logWidth x : ℕ) : ℕ := (stages 0 logWidth).foldl applyStage x

theorem spread_testBit (logWidth x : ℕ) (hx : x < 2 ^ (2 ^ logWidth)) (i : ℕ) :
    (spread logWidth x).testBit i = (decide (4 ∣ i) && x.testBit (i / 4)) :=
  stage_finish hx (stages_correct 0 logWidth x x (stage_start hx)) i



private def remHigh (a b c z : Nat) : Nat :=
  Nat.xor (Nat.xor (Nat.xor z (Nat.shiftLeft z a))
    (Nat.shiftLeft z b)) (Nat.shiftLeft z c)

private def remStep (n a b c low z : Nat) : Nat :=
  Nat.xor (Nat.land z low) (remHigh a b c (Nat.shiftRight z n))

private def remWide (n a b c low z : Nat) : Nat :=
  let c0 := Nat.land z low
  let c1 := Nat.land (Nat.shiftRight z n) low
  let c2 := Nat.land (Nat.shiftRight z (2*n)) low
  let c3 := Nat.shiftRight z (3*n)
  let r2 := Nat.xor c2 (remHigh a b c c3)
  let r1 := Nat.xor c1 (remHigh a b c r2)
  let r0 := Nat.xor c0 (remHigh a b c r1)
  remStep n a b c low r0

private def run (fn : Nat → Nat) : Nat → Nat → Nat
  | 0, z => z
  | k+1, z => run fn k (fn z)



private theorem remStep_eq_horner (n a b c z : ℕ) :
    remStep n a b c (2^n-1) z = hornerLayer n a b c z (z >>> n) := rfl

private theorem remWide_eq_horner (n a b c z : ℕ) :
    remWide n a b c (2^n-1) z =
      remStep n a b c (2^n-1) (chunkHorner n a b c 3 z) := by
  have h2 : (z >>> n) >>> n = z >>> (2*n) := by
    rw [← Nat.shiftRight_add, two_mul]
  have h3 : ((z >>> n) >>> n) >>> n = z >>> (3*n) := by
    rw [← Nat.shiftRight_add, ← Nat.shiftRight_add, show n+(n+n) = 3*n by omega]
  rw [remWide]
  simp only [chunkHorner, hornerLayer, tailMul]
  change _ = remStep n a b c (2^n-1)
    (Nat.xor (Nat.land z (2^n-1)) (remHigh a b c
      (Nat.xor (Nat.land (z >>> n) (2^n-1)) (remHigh a b c
        (Nat.xor (Nat.land ((z >>> n) >>> n) (2^n-1))
          (remHigh a b c (((z >>> n) >>> n) >>> n)))))))
  rw [h3, h2]
  rfl

private theorem quotient_remWide (n a b c z : ℕ) :
    AdjoinRoot.mk (penta n a b c) (poly (remWide n a b c (2^n-1) z)) =
    AdjoinRoot.mk (penta n a b c) (poly z) := by
  rw [remWide_eq_horner, remStep_eq_horner, quotient_hornerLayer n a b c _ _ rfl,
    quotient_chunkHorner]

private theorem remWide_lt {n a b c z : ℕ}
    (hb : b ≤ a) (hc : c ≤ a) (ha : 4*a ≤ n) (hz : z < 2^(4*n)) :
    remWide n a b c (2^n-1) z < 2^n := by
  rw [remWide_eq_horner]
  let high := chunkHorner n a b c 3 z
  have hh : high < 2^(n+3*a) :=
    chunkHorner_lt hb hc 3 z (by simpa only [Nat.mul_comm n 4] using hz)
  have hs : high >>> n < 2^(3*a) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n), ← pow_add,
      Nat.add_comm (3*a) n]
    exact hh
  rw [remStep_eq_horner]
  change ((high &&& (2^n-1)) ^^^ tailMul a b c (high >>> n)) < 2^n
  rw [Nat.and_two_pow_sub_one_eq_mod]
  refine xor_bound (Nat.mod_lt _ (Nat.two_pow_pos n)) ?_
  exact (tailMul_lt hb hc hs).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))


namespace Twofold

private def stageValue (x k i : ℕ) : Bool :=
  if i % (2*k) < k then x.testBit (k * (i / (2*k)) + i % k) else false

private theorem stageValue_block (x k q r : ℕ) (hk : 0 < k) (hr : r < 2*k) :
    stageValue x k (2*k*q+r) = if r < k then x.testBit (k*q+r) else false := by
  unfold stageValue
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  split
  next h =>
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero,
      show 2*k*q+r = k*(2*q)+r by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
  next => rfl

private theorem stageValue_step (x k i : ℕ) (hk : 0 < k) :
    ((stageValue x (2*k) i ||
      (decide (k ≤ i) && stageValue x (2*k) (i-k))) && decide (i%(2*k) < k)) =
      stageValue x k i := by
  set q := i / (2*(2*k))
  set r := i % (2*(2*k))
  have hr : r < 2*(2*k) := Nat.mod_lt _ (by omega)
  have hi : i = 2*(2*k)*q+r := by
    simpa only [Nat.add_comm] using (Nat.mod_add_div i (2*(2*k))).symm
  by_cases hlo : r < 2*k
  · have hid : i = 2*k*(2*q)+r := by rw [hi]; ring
    have hmod : i%(2*k) = r := by rw [hid, Nat.mul_add_mod, Nat.mod_eq_of_lt hlo]
    rw [hmod]
    conv_rhs => rw [hid, stageValue_block x k (2*q) r hk hlo]
    by_cases hhalf : r < k
    · rw [hi, stageValue_block x (2*k) q r (by omega) hr, if_pos hlo, if_pos hhalf,
        show decide (r < k) = true from decide_eq_true hhalf, Bool.and_true]
      have hzero : (decide (k ≤ 2*(2*k)*q+r) &&
        stageValue x (2*k) (2*(2*k)*q+r-k)) = false := by
        cases q with
        | zero => simp [Nat.not_le.mpr hhalf]
        | succ q =>
          have hsub : 2*(2*k)*(q+1)+r-k = 2*(2*k)*q+(3*k+r) := by
            rw [Nat.mul_succ]
            omega
          rw [hsub, stageValue_block x (2*k) q (3*k+r) (by omega) (by omega)]
          simp [show ¬ 3*k+r < 2*k by omega]
      rw [hzero, Bool.or_false]
      ring_nf
    · simp [hhalf]
  · have hr' : r - 2*k < 2*k := by omega
    have hid : i = 2*k*(2*q+1)+(r-2*k) := by
      rw [hi]
      have hM : 2*k*(2*q+1) = 2*(2*k)*q + 2*k := by ring
      omega
    have hmod : i%(2*k) = r-2*k := by rw [hid, Nat.mul_add_mod, Nat.mod_eq_of_lt hr']
    rw [hmod]
    conv_rhs => rw [hid, stageValue_block x k (2*q+1) (r-2*k) hk hr']
    by_cases hhalf : r - 2*k < k
    · rw [hi, stageValue_block x (2*k) q r (by omega) hr, if_neg hlo, if_pos hhalf,
        show decide (r - 2*k < k) = true from decide_eq_true hhalf, Bool.and_true, Bool.false_or]
      have hle : k ≤ 2*(2*k)*q+r := by omega
      have hsub : 2*(2*k)*q+r-k = 2*(2*k)*q+(r-k) := by omega
      rw [show decide (k ≤ 2*(2*k)*q+r) = true from decide_eq_true hle, Bool.true_and, hsub,
        stageValue_block x (2*k) q (r-k) (by omega) (by omega),
        if_pos (show r-k < 2*k by omega)]
      congr 1
      have hr'' : r - k = k + (r - 2*k) := by omega
      rw [hr'']
      ring
    · simp [hhalf]


private def stageMask (k : ℕ) : ℕ → ℕ
  | 0 => 2 ^ k - 1
  | t + 1 =>
    let mask := stageMask k t
    mask ||| (mask <<< (2*k*2^t))

private theorem stageMask_bit (k t i : ℕ) (hk : 0 < k) :
    (stageMask k t).testBit i = (decide (i < 2*k*2^t) && decide (i % (2*k) < k)) := by
  induction t generalizing i with
  | zero =>
    simp only [stageMask, Nat.testBit_two_pow_sub_one, pow_zero, mul_one]
    by_cases hi : i < 2*k
    · simp [hi, Nat.mod_eq_of_lt hi]
    · simp [hi, show ¬ i < k by omega]
  | succ t ih =>
    simp only [stageMask, Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le, ih]
    rw [pow_succ, ← Nat.mul_assoc]
    set d := 2*k*2^t
    have hd : i - d < d ↔ i < d*2 := by
      have hp : 0 < d := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
      omega
    by_cases hi : i < d
    · have hle : ¬ d ≤ i := by omega
      have h' : i < d*2 := by omega
      simp [hi, hle, h']
    · have hle : d ≤ i := by omega
      have hm : (i-d) % (2*k) = i % (2*k) := by
        conv_rhs => rw [show i = d + (i-d) by omega]
        simp only [d, Nat.mul_add_mod]
      simp [hi, hle, hd, hm]


private def Stage (width k x z : ℕ) : Prop :=
  ∀ i, z.testBit i = (decide (i < 2*width) && stageValue x k i)

private theorem stage_start {width x : ℕ} (hx : x < 2^width) :
    Stage width width x x := by
  intro i
  by_cases hi : i < width
  · have h2 : i < 2*width := by omega
    simp [h2, stageValue, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt h2,
      Nat.div_eq_of_lt h2, hi]
  · have hz : x.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
    rw [hz]
    by_cases h2 : i < 2*width
    · simp [h2, stageValue, Nat.mod_eq_of_lt h2, hi]
    · simp [h2]

private theorem stage_finish {width x z : ℕ} (hx : x < 2^width)
    (hz : Stage width 1 x z) (i : ℕ) :
    z.testBit i = (decide (2 ∣ i) && x.testBit (i / 2)) := by
  rw [hz i]
  by_cases hi : i < 2*width
  · have hd : i % 2 < 1 ↔ 2 ∣ i := by omega
    simp [hi, stageValue, hd, Nat.mod_one]
  · have hle : width ≤ i/2 := by omega
    have hz : x.testBit (i/2) = false := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) hle))
    simp [hi, hz]

private theorem stage_step {width k t x z mask : ℕ} (hk : 0 < k)
    (hm : mask = stageMask k t) (hw : 2*k*2^t = 2*width)
    (hz : Stage width (2*k) x z) :
    Stage width k x (Nat.land (Nat.lor z (Nat.shiftLeft z k)) mask) := by
  intro i
  change ((z ||| (z <<< k)) &&& mask).testBit i = _
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, hm, stageMask_bit _ _ _ hk, hw]
  by_cases hi : i < 2*width
  · have hj : i-k < 2*width := by omega
    rw [hz i, hz (i-k)]
    simpa [hi, hj] using stageValue_step x k i hk
  · simp [hi]

private def stages (completed : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | remaining + 1 =>
    let k := 2 ^ remaining
    (k, stageMask k (completed + 1)) :: stages (completed + 1) remaining

private def applyStage (z : ℕ) (stage : ℕ × ℕ) : ℕ :=
  let (k, mask) := stage
  (z ||| (z <<< k)) &&& mask

private theorem stages_correct (completed remaining x z : ℕ)
    (hz : Stage (2 ^ (remaining + completed)) (2 ^ remaining) x z) :
    Stage (2 ^ (remaining + completed)) 1 x ((stages completed remaining).foldl applyStage z) := by
  induction remaining generalizing completed z with
  | zero => exact hz
  | succ remaining ih =>
    have he : remaining + 1 + completed = remaining + (completed + 1) := by omega
    have hw : 2 * (2 : ℕ) ^ remaining * 2 ^ (completed + 1) = 2 * 2 ^ (remaining + 1 + completed) := by
      rw [Nat.mul_assoc, ← pow_add, he]
    have hz' : Stage (2 ^ (remaining + 1 + completed)) (2 * 2 ^ remaining) x z := by
      simpa only [pow_succ'] using hz
    have hn := stage_step (t := completed + 1) (mask := stageMask (2 ^ remaining) (completed + 1))
      (by positivity) rfl hw hz'
    simp only [stages, List.foldl_cons, applyStage]
    rw [he] at hn ⊢
    exact ih (completed + 1) _ hn

/-- Spread bits of an input of width `2 ^ logWidth` to consecutive even positions. -/
def spread (logWidth x : ℕ) : ℕ := (stages 0 logWidth).foldl applyStage x

theorem spread_testBit (logWidth x : ℕ) (hx : x < 2 ^ (2 ^ logWidth)) (i : ℕ) :
    (spread logWidth x).testBit i = (decide (2 ∣ i) && x.testBit (i / 2)) :=
  stage_finish hx (stages_correct 0 logWidth x x (stage_start hx)) i



end Twofold
/-- A binary dilation preserves input bits in every stride-th position. -/
def DilationSpec (stride width : ℕ) (dilate : ℕ → ℕ) : Prop :=
  ∀ z < 2^width, ∀ i, (dilate z).testBit i = (decide (stride ∣ i) && z.testBit (i/stride))

private theorem dilate4_lt {width n z : ℕ} {dilate : ℕ → ℕ}
    (hsem : DilationSpec 4 width dilate) (hn : n ≤ width) (hz : z < 2^n) :
    dilate z < 2^(4*n) := by
  have hz' := hz.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  by_contra! h
  obtain ⟨i, hi, hbit⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow h
  have hi' : n ≤ i/4 := by omega
  have hfalse := Nat.testBit_lt_two_pow
    (hz.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hi'))
  rw [hsem z hz' i, hfalse, Bool.and_false] at hbit
  cases hbit

private def quarticStep (dilate : ℕ → ℕ) (n a b c z : ℕ) : ℕ :=
  remWide n a b c (2^n-1) (dilate z)

private def squareStep (dilate : ℕ → ℕ) (n a b c z : ℕ) : ℕ :=
  remStep n a b c (2^n-1) (remStep n a b c (2^n-1) (dilate z))

private theorem quotient_remStep_exact (n a b c z : ℕ) :
    AdjoinRoot.mk (penta n a b c) (poly (remStep n a b c (2^n-1) z)) =
    AdjoinRoot.mk (penta n a b c) (poly z) := by
  rw [remStep_eq_horner]
  exact quotient_hornerLayer n a b c z _ rfl

-- The bound accompanying the quotient identity keeps the next dilator in its valid range.
private theorem quotient_quartic_run {width n a b c : ℕ} {dilate : ℕ → ℕ}
    (hsem : DilationSpec 4 width dilate)
    (hn : n ≤ width) (hb : b ≤ a) (hc : c ≤ a) (ha : 4*a ≤ n)
    (k z : ℕ) (hz : z < 2^n) :
    let mk := AdjoinRoot.mk (penta n a b c)
    let out := run (quarticStep dilate n a b c) k z
    out < 2^n ∧ mk (poly out) = mk (poly z) ^ (4^k) := by
  dsimp only
  induction k generalizing z with
  | zero => exact ⟨hz, by rw [run, pow_zero, pow_one]⟩
  | succ k ih =>
    have hz' := hz.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
    have hbound : quarticStep dilate n a b c z < 2^n :=
      remWide_lt hb hc ha (dilate4_lt hsem hn hz)
    obtain ⟨hbound', hstep⟩ := ih _ hbound
    have hq : AdjoinRoot.mk (penta n a b c) (poly (quarticStep dilate n a b c z)) =
        AdjoinRoot.mk (penta n a b c) (poly z) ^ 4 := by
      rw [quarticStep, quotient_remWide, poly_quartic (hsem z hz'), map_pow]
    rw [run]
    refine ⟨hbound', ?_⟩
    rw [hstep, hq, ← pow_mul, ← pow_succ']

private theorem quotient_squareStep {width n a b c z : ℕ} {dilate : ℕ → ℕ}
    (hsem : DilationSpec 2 width dilate) (hn : n ≤ width) (hz : z < 2^n) :
    AdjoinRoot.mk (penta n a b c) (poly (squareStep dilate n a b c z)) =
      AdjoinRoot.mk (penta n a b c) (poly z)^2 := by
  have hz' := hz.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  rw [squareStep, quotient_remStep_exact, quotient_remStep_exact, poly_square (hsem z hz'), map_pow]

private theorem poly_one : poly 1 = 1 := by
  ext i
  have hb : (1:ℕ).testBit i = decide (0=i) := by
    simpa only [pow_zero] using (Nat.testBit_two_pow (n := 0) (m := i))
  rw [coeff_poly, hb, coeff_one]
  by_cases h : i=0 <;> simp [bitCoeff, h, eq_comm]

private theorem coprime_of_one {a b : ℕ} (h : a=1 ∨ b=1) :
    IsCoprime (poly a) (poly b) := by
  rcases h with rfl | rfl
  · rw [poly_one]
    exact ⟨1, 0, by ring⟩
  · rw [poly_one]
    exact ⟨0, 1, by ring⟩

private theorem poly_zero : poly 0 = 0 := by
  ext i
  simp [coeff_poly, bitCoeff]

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



private theorem dilate2_lt {width n z : ℕ} {dilate : ℕ → ℕ}
    (hsem : DilationSpec 2 width dilate) (hn : n ≤ width) (hz : z < 2^n) :
    dilate z < 2^(2*n) := by
  have hwidth := hz.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  have hni : n ≤ i/2 := by omega
  have hzero := Nat.testBit_lt_two_pow (hz.trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) hni))
  rw [hsem z hwidth i, hzero, Bool.and_false]

private theorem remStep_lt {n a b c m t z : ℕ}
    (hb : b ≤ a) (hc : c ≤ a) (hnt : n ≤ t) (hmt : m+a ≤ t)
    (hz : z < 2^(n+m)) :
    remStep n a b c (2^n-1) z < 2^t := by
  have hhigh : z >>> n < 2^m := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),
      ← pow_add, Nat.add_comm m n]
    exact hz
  rw [remStep_eq_horner]
  change ((z &&& (2^n-1)) ^^^ tailMul a b c (z >>> n)) < 2^t
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact xor_bound ((Nat.mod_lt z (Nat.two_pow_pos n)).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) hnt)) ((tailMul_lt hb hc hhigh).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) hmt))

private theorem squareStep_lt {width n a b c z : ℕ} {dilate : ℕ → ℕ}
    (hsem : DilationSpec 2 width dilate) (hn : n ≤ width)
    (hb : b ≤ a) (hc : c ≤ a) (ha : 4*a ≤ n) (hz : z < 2^n) :
    squareStep dilate n a b c z < 2^n := by
  have hd := dilate2_lt hsem hn hz
  have hfirst := remStep_lt (m := n) (t := n+a) hb hc (by omega) (by omega)
    (show dilate z < 2^(n+n) by simpa only [two_mul] using hd)
  exact remStep_lt (m := a) (t := n) hb hc le_rfl (by omega) hfirst

/-- Continue a mixed Frobenius trace from any already-reduced coefficient word. -/
def mixedTraceFrom (dilate2 dilate4 : ℕ → ℕ) (n a b c j z : ℕ) : ℕ :=
  let out := run (quarticStep dilate4 n a b c) (j/2) z
  if j%2 = 0 then out else squareStep dilate2 n a b c out

private theorem mixedTraceFrom_sound {width2 width4 n a b c j z : ℕ}
    {dilate2 dilate4 : ℕ → ℕ}
    (hsem2 : DilationSpec 2 width2 dilate2) (hsem4 : DilationSpec 4 width4 dilate4)
    (hn2 : n ≤ width2) (hn4 : n ≤ width4)
    (hb : b ≤ a) (hc : c ≤ a) (ha : 4*a ≤ n) (hz : z < 2^n) :
    let mk := AdjoinRoot.mk (penta n a b c)
    let v := mixedTraceFrom dilate2 dilate4 n a b c j z
    v < 2^n ∧ mk (poly v) = mk (poly z) ^ (2^j) := by
  let mk := AdjoinRoot.mk (penta n a b c)
  let out := run (quarticStep dilate4 n a b c) (j/2) z
  obtain ⟨hbound, hq⟩ := quotient_quartic_run hsem4 hn4 hb hc ha (j/2) z hz
  change out < 2^n at hbound
  change mk (poly out) = mk (poly z) ^ (4^(j/2)) at hq
  have hpow : (4 : ℕ)^(j/2) = 2^(2*(j/2)) := by
    rw [pow_mul]
    rfl
  rw [hpow] at hq
  let v := if j%2 = 0 then out else squareStep dilate2 n a b c out
  change v < 2^n ∧ mk (poly v) = _
  dsimp only [v]
  by_cases he : j%2 = 0
  · rw [if_pos he]
    exact ⟨hbound, (show 2*(j/2) = j by omega) ▸ hq⟩
  · rw [if_neg he]
    refine ⟨squareStep_lt hsem2 hn2 hb hc ha hbound, ?_⟩
    rw [quotient_squareStep hsem2 hn2 hbound, hq, ← pow_mul,
      ← pow_succ, show 2*(j/2)+1 = j by omega]

private theorem coprime_from_checkpoint_word {fuel n a b c j out : ℕ}
    (hTrace : AdjoinRoot.mk (penta n a b c) (poly out) =
      AdjoinRoot.mk (penta n a b c) X ^ (2^j))
    (hcheck : coprimeBits fuel (pentaBits n a b c) (out ^^^ 2) = true) :
    IsCoprime (penta n a b c) (X ^ (2^j) - X) := by
  let f := penta n a b c
  let mk := AdjoinRoot.mk f
  let g : (ZMod 2)[X] := X^(2^j) - X
  let r := poly (out ^^^ 2)
  have hsmall := coprimeBits_sound hcheck
  rw [poly_pentaBits] at hsmall
  change IsCoprime f r at hsmall
  have hTrace' : mk (poly out) = mk (X^(2^j)) := hTrace.trans (map_pow mk X _).symm
  have htwo : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
  have hneg : -(X : (ZMod 2)[X]) = X := by linear_combination -htwo * X
  have hmaps : mk g = mk r := by
    have he : g = X^(2^j) + X := by
      dsimp [g]
      rw [sub_eq_add_neg, hneg]
    rw [he, map_add, ← hTrace']
    change _ = mk (poly (out ^^^ 2))
    rw [poly_xor, poly_two, map_add]
  obtain ⟨q, hq⟩ := (AdjoinRoot.mk_eq_mk (f := f)).mp hmaps
  have hreplace : r = g + f*(-q) := by linear_combination -hq
  rw [hreplace] at hsmall
  exact hsmall.of_add_mul_left_right

/-- The state is the previous checkpoint and its coefficient word, so each new entry
needs only the additional Frobenius steps. -/
def checkCheckpointsFrom (dilate2 dilate4 : ℕ → ℕ) (fuel n a b c : ℕ) :
    List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | j::js, previous, z =>
    if previous ≤ j then
      let out := mixedTraceFrom dilate2 dilate4 n a b c (j-previous) z
      coprimeBits fuel (pentaBits n a b c) (out ^^^ 2) &&
        checkCheckpointsFrom dilate2 dilate4 fuel n a b c js j out
    else false

private theorem checkCheckpointsFrom_sound
    {width2 width4 fuel n a b c : ℕ} {dilate2 dilate4 : ℕ → ℕ}
    (hsem2 : DilationSpec 2 width2 dilate2) (hsem4 : DilationSpec 4 width4 dilate4)
    (hn2 : n ≤ width2) (hn4 : n ≤ width4)
    (hb : b ≤ a) (hc : c ≤ a) (ha : 4*a ≤ n) (js : List ℕ)
    {previous z : ℕ} (hz : z < 2^n)
    (hpre : AdjoinRoot.mk (penta n a b c) (poly z) =
      AdjoinRoot.mk (penta n a b c) X ^ (2^previous))
    (hcheck : checkCheckpointsFrom dilate2 dilate4 fuel n a b c js previous z = true) :
    ∀ j ∈ js, IsCoprime (penta n a b c) (X ^ (2^j) - X) := by
  induction js generalizing previous z with
  | nil => simp
  | cons j js ih =>
    by_cases horder : previous ≤ j
    · let out := mixedTraceFrom dilate2 dilate4 n a b c (j-previous) z
      have htrue : (coprimeBits fuel (pentaBits n a b c) (out ^^^ 2) &&
          checkCheckpointsFrom dilate2 dilate4 fuel n a b c js j out) = true := by
        simpa only [checkCheckpointsFrom, if_pos horder] using hcheck
      obtain ⟨hthis, hrest⟩ := Bool.and_eq_true_iff.mp htrue
      obtain ⟨hnewbound, htrace⟩ := mixedTraceFrom_sound hsem2 hsem4 hn2 hn4 hb hc ha
        (j := j-previous) hz
      have hstep : AdjoinRoot.mk (penta n a b c) (poly out) =
          AdjoinRoot.mk (penta n a b c) X ^ (2^j) := by
        rw [htrace, hpre, ← pow_mul, ← pow_add, Nat.add_sub_of_le horder]
      intro j' hj'
      rcases List.mem_cons.mp hj' with rfl | hmem
      · exact coprime_from_checkpoint_word hstep hthis
      · exact ih hnewbound hstep hrest j' hmem
    · simp only [checkCheckpointsFrom, if_neg horder, Bool.false_eq_true] at hcheck

/-- Distinct prime divisors in reverse order give increasing checkpoint exponents. -/
def checkpointSchedule (n : ℕ) : List ℕ :=
  (n.primeFactorsList.eraseDups.reverse).map (n / ·)

theorem checkpointSchedule_has_prime {n q : ℕ} (hn : n ≠ 0)
    (hq : q.Prime) (hdiv : q ∣ n) : n/q ∈ checkpointSchedule n := by
  unfold checkpointSchedule
  exact List.mem_map.mpr ⟨q, List.mem_reverse.mpr
    (List.mem_eraseDups.mpr ((Nat.mem_primeFactorsList_iff_dvd hn hq).mpr hdiv)), rfl⟩

/-- Check all prime-divisor checkpoints, using one continued trace per degree. -/
def checkCoprimeRow (dilate2 dilate4 : ℕ → ℕ) (fuel n a b c : ℕ) : Bool :=
  checkCheckpointsFrom dilate2 dilate4 fuel n a b c (checkpointSchedule n) 0 2

theorem checkCoprimeRow_sound
    {width2 width4 fuel n a b c : ℕ} {dilate2 dilate4 : ℕ → ℕ}
    (hsem2 : DilationSpec 2 width2 dilate2) (hsem4 : DilationSpec 4 width4 dilate4)
    (hn2 : n ≤ width2) (hn4 : n ≤ width4)
    (hb : b ≤ a) (hc : c ≤ a) (ha : 4*a ≤ n) (hn : 2 ≤ n)
    (hcheck : checkCoprimeRow dilate2 dilate4 fuel n a b c = true) :
    ∀ q, q.Prime → q ∣ n →
      IsCoprime (X ^ n + X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X]) (X ^ (2^(n/q)) - X) := by
  have hz : 2 < (2:ℕ)^n :=
    (by decide : 2 < (2:ℕ)^2).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  have hpre : AdjoinRoot.mk (penta n a b c) (poly 2) =
      AdjoinRoot.mk (penta n a b c) X ^ ((2 : ℕ)^0) := by
    rw [poly_two, pow_zero, pow_one]
  intro q hq hdiv
  exact checkCheckpointsFrom_sound hsem2 hsem4 hn2 hn4 hb hc ha (checkpointSchedule n)
    hz hpre hcheck (n/q) (checkpointSchedule_has_prime (by omega) hq hdiv)



private theorem row_dilation2 : DilationSpec 2 256 (Twofold.spread 8) := by
  intro z hz i
  exact Twofold.spread_testBit 8 z hz i

private theorem row_dilation4 : DilationSpec 4 256 (spread 8) := by
  intro z hz i
  exact spread_testBit 8 z hz i

open OMA.R_oeis_a344146_R1_H1_R1 (packedWitness)

private def selectedSchedule (n : ℕ) : List ℕ := if 2 ∣ n then [n / 2] else []

private theorem selected_schedule_member {n : ℕ} (h : 2 ∣ n) :
    n / 2 ∈ selectedSchedule n := by
  simp [selectedSchedule, h]

private def checkSelectedRow (d2 d4 : ℕ → ℕ) (bits n : ℕ) : Bool :=
  let row := bits >>> (18 * (n - 4))
  let a := row % 64
  let b := (row >>> 6) % 64
  let c := (row >>> 12) % 64
  let js := selectedSchedule n
  if js.isEmpty then true
  else decide (b ≤ a ∧ c ≤ a ∧ 4 * a ≤ n) &&
    checkCheckpointsFrom d2 d4 (2*n+1) n a b c js 0 2

private theorem selectedRow_sound {width2 width4 bits n j : ℕ} {d2 d4 : ℕ → ℕ}
    (hsem2 : DilationSpec 2 width2 d2) (hsem4 : DilationSpec 4 width4 d4)
    (hn2 : n ≤ width2) (hn4 : n ≤ width4) (hn : 2 ≤ n)
    (hcheck : checkSelectedRow d2 d4 bits n = true)
    (hj : j ∈ selectedSchedule n) :
    let row := bits >>> (18 * (n - 4))
    let a := row % 64
    let b := (row >>> 6) % 64
    let c := (row >>> 12) % 64
    IsCoprime (penta n a b c) (X ^ (2 ^ j) - X) := by
  have hnotempty : (selectedSchedule n).isEmpty = false := by
    cases he : selectedSchedule n with
    | nil => simp [he] at hj
    | cons a as => rfl
  simp only [checkSelectedRow, hnotempty, Bool.false_eq_true, if_false] at hcheck
  obtain ⟨hguard, hrow⟩ := Bool.and_eq_true_iff.mp hcheck
  obtain ⟨hb, hc, ha⟩ := of_decide_eq_true hguard
  have hz : 2 < (2 : ℕ) ^ n :=
    (by decide : 2 < (2 : ℕ) ^ 2).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  exact checkCheckpointsFrom_sound hsem2 hsem4 hn2 hn4 hb hc ha (selectedSchedule n) hz
    (by rw [poly_two, pow_zero, pow_one]) hrow j hj

private def checkSelectedBlock (d2 d4 : ℕ → ℕ) (bits start len : ℕ) : Bool :=
  (List.range' start len).all (checkSelectedRow d2 d4 bits)

private theorem selectedBlock_at {bits start len n : ℕ} {d2 d4 : ℕ → ℕ}
    (h : checkSelectedBlock d2 d4 bits start len = true)
    (hlo : start ≤ n) (hhi : n < start + len) :
    checkSelectedRow d2 d4 bits n = true := by
  unfold checkSelectedBlock at h
  exact List.all_eq_true.mp h n (List.mem_range'_1.mpr ⟨hlo, hhi⟩)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c20 :
    {_u : Unit // checkSelectedBlock (Twofold.spread 8) (spread 8) packedWitness.choose 20
      32 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c52 :
    {_u : Unit // checkSelectedBlock (Twofold.spread 8) (spread 8) packedWitness.choose 52
      32 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c84 :
    {_u : Unit // checkSelectedBlock (Twofold.spread 8) (spread 8) packedWitness.choose 84
      32 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c116 :
    {_u : Unit // checkSelectedBlock (Twofold.spread 8) (spread 8) packedWitness.choose 116
      32 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c148 :
    {_u : Unit // checkSelectedBlock (Twofold.spread 8) (spread 8) packedWitness.choose 148
      32 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c180 :
    {_u : Unit // checkSelectedBlock (Twofold.spread 8) (spread 8) packedWitness.choose 180
      32 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c212 :
    {_u : Unit // checkSelectedBlock (Twofold.spread 8) (spread 8) packedWitness.choose 212
      32 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c244 :
    {_u : Unit // checkSelectedBlock (Twofold.spread 8) (spread 8) packedWitness.choose 244
      12 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

private theorem joinChecks {lo mid hi : ℕ}
    (hl : ∀ n, lo ≤ n → n < mid → checkSelectedRow (Twofold.spread 8) (spread 8) packedWitness.choose n = true)
    (hr : ∀ n, mid ≤ n → n < hi → checkSelectedRow (Twofold.spread 8) (spread 8) packedWitness.choose n = true)
    (n : ℕ) (hlo : lo ≤ n) (hhi : n < hi) :
    checkSelectedRow (Twofold.spread 8) (spread 8) packedWitness.choose n = true := by
  by_cases h : n < mid
  · exact hl n hlo h
  · exact hr n (by omega) hhi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem verifiedRows :
    ∀ n, 20 ≤ n → n < 256 →
      checkSelectedRow (Twofold.spread 8) (spread 8) packedWitness.choose n = true :=
  (joinChecks (lo := 20) (mid := 148) (hi := 256)
  (joinChecks (lo := 20) (mid := 84) (hi := 148)
  (joinChecks (lo := 20) (mid := 52) (hi := 84)
  (fun n hlo hhi => selectedBlock_at c20.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c52.property hlo hhi))
  (joinChecks (lo := 84) (mid := 116) (hi := 148)
  (fun n hlo hhi => selectedBlock_at c84.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c116.property hlo hhi)))
  (joinChecks (lo := 148) (mid := 212) (hi := 256)
  (joinChecks (lo := 148) (mid := 180) (hi := 212)
  (fun n hlo hhi => selectedBlock_at c148.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c180.property hlo hhi))
  (joinChecks (lo := 212) (mid := 244) (hi := 256)
  (fun n hlo hhi => selectedBlock_at c212.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c244.property hlo hhi))))

end UltraScoutPenta.Coprime

theorem OMA.solution : OMA.R_oeis_a344146_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi heven
  by_cases hsmall : n < 20
  · exact A344146H2SmallRows.rowsThrough19_H2 n (by omega) (by omega) 2 (by decide) heven
  have hrow := UltraScoutPenta.Coprime.verifiedRows n (by omega) (by omega)
  have hmem := UltraScoutPenta.Coprime.selected_schedule_member heven
  have h := UltraScoutPenta.Coprime.selectedRow_sound (n := n) (j := n / 2)
    UltraScoutPenta.Coprime.row_dilation2 UltraScoutPenta.Coprime.row_dilation4 (by omega) (by omega) (by omega) hrow hmem
  exact h
