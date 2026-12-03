import OMAReductions.R_oeis_a344146_R1_H1_R1_H1_R1
import Mathlib

namespace A344146QuadLowerCore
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



-- Verbatim static function from A344146QuadLowerCoreQuadSync.lean.
private def mask4_12288 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def mask4_6144 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def mask4_3072 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def mask4_1536 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def mask4_768 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def mask4_384 : Nat := 0xffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff
private def mask4_192 : Nat := 0xffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff
private def mask4_96 : Nat := 0xffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff
private def mask4_48 : Nat := 0xffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff
private def mask4_24 : Nat := 0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff
private def mask4_12 : Nat := 0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f
private def mask4_6 : Nat := 0x3030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303
private def mask4_3 : Nat := 0x11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111

private def dil4_8192 (z : Nat) : Nat :=
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 12288)) mask4_12288
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 6144)) mask4_6144
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 3072)) mask4_3072
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 1536)) mask4_1536
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 768)) mask4_768
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 384)) mask4_384
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 192)) mask4_192
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 96)) mask4_96
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 48)) mask4_48
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 24)) mask4_24
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 12)) mask4_12
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 6)) mask4_6
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 3)) mask4_3
  z

private def benchmarkMasks : List (ℕ × ℕ) := [
  (12288, mask4_12288),
  (6144, mask4_6144),
  (3072, mask4_3072),
  (1536, mask4_1536),
  (768, mask4_768),
  (384, mask4_384),
  (192, mask4_192),
  (96, mask4_96),
  (48, mask4_48),
  (24, mask4_24),
  (12, mask4_12),
  (6, mask4_6),
  (3, mask4_3)
]

private theorem benchmarkMasks_eq : stages 0 13 = benchmarkMasks := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem benchmark_eq (z : ℕ) : dil4_8192 z = spread 13 z := by
  unfold spread
  rw [benchmarkMasks_eq]
  rfl

/-- The benchmark's exact static function spreads every bit to four times its index. -/
theorem benchmark_dilation_bit (z : ℕ) (hz : z < 2 ^ (8192 : ℕ)) (i : ℕ) :
    (dil4_8192 z).testBit i = (decide (4 ∣ i) && z.testBit (i / 4)) := by
  rw [benchmark_eq]
  apply spread_testBit 13 z _ i
  have h : (2 : ℕ)^13 = 8192 := by decide
  simpa only [h] using hz

/-- Polynomial reflection for the same static function used in the benchmark. -/
theorem benchmark_dilation_poly (z : ℕ) (hz : z < 2 ^ (8192 : ℕ)) :
    poly (dil4_8192 z) = (poly z)^4 :=
  poly_quartic (benchmark_dilation_bit z hz)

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


-- Static definitions below are the benchmark's exact functions.
private def mask2_4096 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def mask2_2048 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def mask2_1024 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def mask2_512 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def mask2_256 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def mask2_128 : Nat := 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff
private def mask2_64 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff
private def mask2_32 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff
private def mask2_16 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
private def mask2_8 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
private def mask2_4 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
private def mask2_2 : Nat := 0x3333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333
private def mask2_1 : Nat := 0x5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555

private def dil2_8192 (z : Nat) : Nat :=
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 4096)) mask2_4096
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 2048)) mask2_2048
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 1024)) mask2_1024
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 512)) mask2_512
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 256)) mask2_256
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 128)) mask2_128
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 64)) mask2_64
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 32)) mask2_32
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 16)) mask2_16
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 8)) mask2_8
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 4)) mask2_4
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 2)) mask2_2
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 1)) mask2_1
  z

private def benchmarkMasks : List (ℕ × ℕ) := [
  (4096, mask2_4096),
  (2048, mask2_2048),
  (1024, mask2_1024),
  (512, mask2_512),
  (256, mask2_256),
  (128, mask2_128),
  (64, mask2_64),
  (32, mask2_32),
  (16, mask2_16),
  (8, mask2_8),
  (4, mask2_4),
  (2, mask2_2),
  (1, mask2_1)
]

private theorem benchmarkMasks_eq : stages 0 13 = benchmarkMasks := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem benchmark_eq (z : ℕ) : dil2_8192 z = spread 13 z := by
  unfold spread
  rw [benchmarkMasks_eq]
  rfl

theorem benchmark_dilation_bit (z : ℕ) (hz : z < 2 ^ (8192 : ℕ)) (i : ℕ) :
    (dil2_8192 z).testBit i = (decide (2 ∣ i) && z.testBit (i / 2)) := by
  rw [benchmark_eq]
  apply spread_testBit 13 z _ i
  have h : (2 : ℕ)^13 = 8192 := by decide
  simpa only [h] using hz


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

/-- Fourfold steps, with one ordinary square exactly when the number of squarings is odd. -/
def fastMixedCycle (dilate2 dilate4 : ℕ → ℕ) (n a b c : ℕ) : ℕ :=
  let out := run (quarticStep dilate4 n a b c) (n/2) 2
  if n%2 = 0 then out else squareStep dilate2 n a b c out

private theorem quotient_mixed_run {width2 width4 n a b c : ℕ} {dilate2 dilate4 : ℕ → ℕ}
    (hsem2 : DilationSpec 2 width2 dilate2) (hsem4 : DilationSpec 4 width4 dilate4)
    (hn2 : n ≤ width2) (hn4 : n ≤ width4)
    (hb : b ≤ a) (hc : c ≤ a) (ha : 4*a ≤ n) (hn : 2 ≤ n) :
    let mk := AdjoinRoot.mk (penta n a b c)
    mk (poly (fastMixedCycle dilate2 dilate4 n a b c)) = mk X ^ (2^n) := by
  let mk := AdjoinRoot.mk (penta n a b c)
  let out := run (quarticStep dilate4 n a b c) (n/2) 2
  have hz : 2 < (2:ℕ)^n :=
    (by decide : 2 < (2:ℕ)^2).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  obtain ⟨hbound, hq⟩ := quotient_quartic_run hsem4 hn4 hb hc ha (n/2) 2 hz
  change out < 2^n at hbound
  change mk (poly out) = mk (poly 2) ^ (4^(n/2)) at hq
  rw [poly_two] at hq
  have hpow : (4 : ℕ)^(n/2) = 2^(2*(n/2)) := by
    rw [pow_mul]
    rfl
  rw [hpow] at hq
  change mk (poly (if n%2 = 0 then out else squareStep dilate2 n a b c out)) = _
  by_cases he : n%2 = 0
  · rw [if_pos he, hq, show 2*(n/2) = n by omega]
  · rw [if_neg he, quotient_squareStep hsem2 hn2 hbound, hq, ← pow_mul,
      ← pow_succ, show 2*(n/2)+1 = n by omega]

/-- A successful mixed Frobenius certificate reflects to polynomial divisibility. -/
theorem fastMixedCycle_sound {width2 width4 n a b c : ℕ} {dilate2 dilate4 : ℕ → ℕ}
    (hsem2 : DilationSpec 2 width2 dilate2) (hsem4 : DilationSpec 4 width4 dilate4)
    (hn2 : n ≤ width2) (hn4 : n ≤ width4)
    (hb : b ≤ a) (hc : c ≤ a) (ha : 4*a ≤ n) (hn : 2 ≤ n)
    (htrace : fastMixedCycle dilate2 dilate4 n a b c = 2) :
    (X ^ n + X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X]) ∣ X ^ (2^n) - X := by
  have h := quotient_mixed_run hsem2 hsem4 hn2 hn4 hb hc ha hn
  change AdjoinRoot.mk (penta n a b c) (poly (fastMixedCycle dilate2 dilate4 n a b c)) =
    AdjoinRoot.mk (penta n a b c) X ^ (2^n) at h
  rw [htrace, poly_two, ← map_pow] at h
  change penta n a b c ∣ _
  exact AdjoinRoot.mk_eq_zero.mp
    ((map_sub (AdjoinRoot.mk (penta n a b c)) _ _).trans (sub_eq_zero.mpr h.symm))

def fastMixedCycle8192 (n a b c : ℕ) : ℕ :=
  fastMixedCycle Twofold.dil2_8192 dil4_8192 n a b c

theorem fastMixedCycle8192_sound {n a b c : ℕ}
    (hn : n ≤ 8192) (hb : b ≤ a) (hc : c ≤ a) (ha : 4*a ≤ n) (hmin : 2 ≤ n)
    (htrace : fastMixedCycle8192 n a b c = 2) :
    (X ^ n + X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X]) ∣ X ^ (2^n) - X :=
  fastMixedCycle_sound Twofold.benchmark_dilation_bit benchmark_dilation_bit
    hn hn hb hc ha hmin htrace


open OMA.R_oeis_a344146_R1_H1_R1 (packedWitness)

private def smallReduce (n a b c : ℕ) : ℕ → ℕ → ℕ
  | 0, z => z
  | k+1, z =>
    if z >>> n = 0 then z
    else smallReduce n a b c k (remStep n a b c (2^n-1) z)

private theorem quotient_smallReduce (n a b c k z : ℕ) :
    AdjoinRoot.mk (penta n a b c) (poly (smallReduce n a b c k z)) =
    AdjoinRoot.mk (penta n a b c) (poly z) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [smallReduce]
    split
    · rfl
    · rw [ih, quotient_remStep_exact]

private def smallCycle (n a b c : ℕ) : ℕ → ℕ → Option ℕ
  | 0, z => some z
  | k+1, z =>
    if z < 2^32 then
      smallCycle n a b c k (smallReduce n a b c (2*n) (Twofold.spread 5 z))
    else none

private theorem smallCycle_reflect {n a b c k z out : ℕ}
    (h : smallCycle n a b c k z = some out) :
    AdjoinRoot.mk (penta n a b c) (poly out) =
      AdjoinRoot.mk (penta n a b c) (poly z) ^ (2^k) := by
  induction k generalizing z with
  | zero =>
    obtain rfl : z = out := by simpa only [smallCycle, Option.some.injEq] using h
    simp
  | succ k ih =>
    rw [smallCycle] at h
    split at h
    next hz =>
      have hs (i : ℕ) : (Twofold.spread 5 z).testBit i =
          (decide (2 ∣ i) && z.testBit (i/2)) :=
        Twofold.spread_testBit 5 z hz i
      rw [ih h, quotient_smallReduce, poly_square hs, map_pow, ← pow_mul, ← pow_succ']
    next => cases h

private theorem smallCycle_dvd {n a b c : ℕ}
    (htrace : smallCycle n a b c n 2 = some 2) :
    penta n a b c ∣ X ^ (2^n) - X := by
  have h := smallCycle_reflect htrace
  rw [poly_two, ← map_pow] at h
  exact AdjoinRoot.mk_eq_zero.mp
    ((map_sub (AdjoinRoot.mk (penta n a b c)) _ _).trans (sub_eq_zero.mpr h.symm))

private def smallRowCheck (bits n : ℕ) : Bool :=
  let row := bits >>> (18*(n-4))
  let a := row % 64
  let b := (row >>> 6) % 64
  let c := (row >>> 12) % 64
  decide (0 < c ∧ c < b ∧ b < a ∧ a < n ∧ smallCycle n a b c n 2 = some 2)

private def smallBlockCheck (bits : ℕ) : Bool :=
  (List.range 16).all fun i => smallRowCheck bits (i+4)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 1000000 in
private def smallBlockCertificate : {_b : Bool // smallBlockCheck packedWitness.choose = true} := by
  refine ⟨true, ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

/-- The exact fixed-table row goal for each degree from 4 to 19 inclusive. -/
theorem rowsThrough19 (n : ℕ) (hlo : 4 ≤ n) (hhi : n ≤ 19) :
    let bits := packedWitness.choose
    let row := bits >>> (18*(n-4))
    let a := row % 64
    let b := (row >>> 6) % 64
    let c := (row >>> 12) % 64
    let f := (X ^ n + X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X])
    0 < c ∧ c < b ∧ b < a ∧ a < n ∧ f ∣ X ^ (2 ^ n) - X := by
  have hm : n-4 ∈ List.range 16 := List.mem_range.mpr (by omega)
  have hc := List.all_eq_true.mp smallBlockCertificate.property (n-4) hm
  rw [Nat.sub_add_cancel hlo] at hc
  unfold smallRowCheck at hc
  obtain ⟨hc, hcb, hba, han, hcycle⟩ := of_decide_eq_true hc
  exact ⟨hc, hcb, hba, han, smallCycle_dvd hcycle⟩

end A344146QuadLowerCore

namespace A344146QuadLower

open Polynomial
open OMA.R_oeis_a344146_R1_H1_R1 (packedWitness)

def rowGoal (n row : ℕ) : Prop :=
  let a := row % 64
  let b := (row >>> 6) % 64
  let c := (row >>> 12) % 64
  0 < c ∧ c < b ∧ b < a ∧ a < n ∧
    (X ^ n + X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X]) ∣ X ^ (2 ^ n) - X

noncomputable def packedRow (n : ℕ) : ℕ := packedWitness.choose >>> (18 * (n - 4))

private def sliceBits (bits start len : ℕ) : ℕ :=
  (bits >>> (18 * (start - 4))) % 2 ^ (18 * len)

private theorem column_eq {bits start len i shift : ℕ}
    (hstart : 4 ≤ start) (hi : i < len) (hshift : shift + 6 ≤ 18) :
    ((sliceBits bits start len >>> (18 * i)) >>> shift) % 64 =
      (((bits >>> (18 * (start + i - 4))) >>> shift) % 64) := by
  apply Nat.eq_of_testBit_eq
  intro bit
  change (((sliceBits bits start len >>> (18 * i)) >>> shift) % (2 ^ 6)).testBit bit =
    (((bits >>> (18 * (start + i - 4))) >>> shift) % (2 ^ 6)).testBit bit
  simp only [sliceBits, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hb : bit < 6
  · have hcap : 18 * i + (shift + bit) < 18 * len := by omega
    have hindex :
        18 * (start - 4) + (18 * i + (shift + bit)) =
          18 * (start + i - 4) + (shift + bit) := by omega
    simp [hb, hcap, hindex]
  · simp [hb]

private theorem slice_sound {start len chunk : ℕ} (hstart : 4 ≤ start)
    (hchunk : sliceBits packedWitness.choose start len = chunk)
    (hc : ∀ i : ℕ, i < len → rowGoal (start + i) (chunk >>> (18 * i)))
    (n : ℕ) (hn1 : start ≤ n) (hn2 : n < start + len) : rowGoal n (packedRow n) := by
  let i := n - start
  have hi : i < len := by dsimp [i]; omega
  have heq : start + i = n := Nat.add_sub_of_le hn1
  have hrow := hc i hi
  have ha := column_eq (bits := packedWitness.choose) (shift := 0) hstart hi (by decide)
  have hb := column_eq (bits := packedWitness.choose) (shift := 6) hstart hi (by decide)
  have hc' := column_eq (bits := packedWitness.choose) (shift := 12) hstart hi (by decide)
  rw [hchunk, heq, Nat.shiftRight_zero, Nat.shiftRight_zero] at ha
  rw [hchunk, heq] at hb hc'
  rw [heq] at hrow
  dsimp only [rowGoal, packedRow] at hrow ⊢
  rwa [← ha, ← hb, ← hc']

private def checkRow (n row : ℕ) : Bool :=
  let a := row % 64
  let b := (row >>> 6) % 64
  let c := (row >>> 12) % 64
  decide (0 < c ∧ c < b ∧ b < a ∧ a < n ∧ n ≤ 8192 ∧ 4 * a ≤ n ∧
    A344146QuadLowerCore.fastMixedCycle8192 n a b c = 2)

private theorem checkRow_sound {n row : ℕ} (h : checkRow n row = true) : rowGoal n row := by
  unfold checkRow at h
  obtain ⟨hc, hcb, hba, han, hcap, hquartic, htrace⟩ := of_decide_eq_true h
  exact ⟨hc, hcb, hba, han, A344146QuadLowerCore.fastMixedCycle8192_sound
    hcap hba.le (hcb.le.trans hba.le) hquartic (by omega) htrace⟩

private def checkBlock (start len chunk : ℕ) : Bool :=
  (List.range len).all fun i ↦ checkRow (start + i) (chunk >>> (18 * i))

private abbrev Cert (start len chunk : ℕ) :=
  {_u : Unit // 4 ≤ start ∧ sliceBits packedWitness.choose start len = chunk ∧
    checkBlock start len chunk = true}

private theorem certified {start len chunk : ℕ} (c : Cert start len chunk) (n : ℕ)
    (hn1 : start ≤ n) (hn2 : n < start + len) : rowGoal n (packedRow n) :=
  slice_sound c.property.1 c.property.2.1
    (fun i hi ↦ checkRow_sound (List.all_eq_true.mp c.property.2.2 i (List.mem_range.mpr hi)))
    n hn1 hn2
private theorem joinIntervals {lo mid hi : ℕ}
    (left : ∀ n : ℕ, lo ≤ n → n < mid → rowGoal n (packedRow n))
    (right : ∀ n : ℕ, mid ≤ n → n < hi → rowGoal n (packedRow n))
    (n : ℕ) (hn1 : lo ≤ n) (hn2 : n < hi) : rowGoal n (packedRow n) := by
  by_cases hn : n < mid
  · exact left n hn1 hn
  · exact right n (Nat.le_of_not_gt hn) hn2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c20 : Cert 20 3 0x1085042141083 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c23 : Cert 23 3 0x10830431010c5 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c26 : Cert 26 3 0x10830421410c4 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c29 : Cert 29 3 0x1083044181084 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c32 : Cert 32 3 0x10c40431820c7 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c35 : Cert 35 3 0x11060841420c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c38 : Cert 38 3 0x3105083141146 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c41 : Cert 41 3 0x3106042141083 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c44 : Cert 44 3 0x3105043101105 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c47 : Cert 47 3 0x4146083141105 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c50 : Cert 50 3 0x10830431820c4 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c53 : Cert 53 3 0x10860c6201086 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c56 : Cert 56 3 0x1146083142107 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c59 : Cert 59 3 0x1085084142107 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c62 : Cert 62 3 0x10c4044143146 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c65 : Cert 65 3 0x10850421010c4 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c68 : Cert 68 3 0x10c5085181147 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c71 : Cert 71 3 0x20c40c92810c5 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c74 : Cert 74 3 0x2105043181086 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c77 : Cert 77 3 0x20c40c5182146 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c80 : Cert 80 3 0x10c8083182109 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c83 : Cert 83 3 0x1088044142107 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c86 : Cert 86 3 0x21870451c2146 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c89 : Cert 89 3 0x1148083143146 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c92 : Cert 92 3 0x1146083182146 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c95 : Cert 95 3 0x2106189281147 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c98 : Cert 98 3 0x2146043183107 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c101 : Cert 101 3 0x11090c5181187 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c104 : Cert 104 3 0x11460421c10c4 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c107 : Cert 107 3 0x21050441841c9 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c110 : Cert 110 3 0x31050841c1106 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c113 : Cert 113 3 0x51c80831420c5 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c116 : Cert 116 3 0x2146042141084 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c119 : Cert 119 3 0x11480431041c9 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c122 : Cert 122 3 0x5187044201086 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c125 : Cert 125 3 0x10c70841c5187 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c128 : Cert 128 3 0x1083044141087 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c131 : Cert 131 3 0x22091052020c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c134 : Cert 134 3 0x20c50c4181147 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c137 : Cert 137 3 0x314804720110b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c140 : Cert 140 3 0x10ca044281106 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c143 : Cert 143 3 0x11460841c20c5 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c146 : Cert 146 3 0x31470842c20c5 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c149 : Cert 149 3 0x108308414724a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c152 : Cert 152 3 0x51870c51820c6 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c155 : Cert 155 3 0x21460c5184147 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c158 : Cert 158 3 0x20c5107205188 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c161 : Cert 161 3 0x31871072020c6 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c164 : Cert 164 3 0x11460c824720a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c167 : Cert 167 3 0x51880833c2106 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c170 : Cert 170 3 0x51870851820c6 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c173 : Cert 173 3 0x2106083242148 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c176 : Cert 176 3 0x21c80831420cb :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c179 : Cert 179 3 0x11870c4181084 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c182 : Cert 182 3 0x7209107201188 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c185 : Cert 185 3 0x51871882410c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c188 : Cert 188 3 0x61c8085182146 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c191 : Cert 191 3 0x41c90421c4187 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c194 : Cert 194 3 0x10830832020c4 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c197 : Cert 197 3 0x11090c5182109 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c200 : Cert 200 3 0x41870831820c5 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c203 : Cert 203 3 0x21490841411c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c206 : Cert 206 3 0x10c904624524a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c209 : Cert 209 3 0x828b0c42420c5 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c212 : Cert 212 3 0x10c5085183107 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c215 : Cert 215 3 0x41460431c3146 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c218 : Cert 218 3 0x620b0442011c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c221 : Cert 221 3 0x2105084142188 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c224 : Cert 224 3 0x31ca045283209 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c227 : Cert 227 3 0x110a04220424a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c230 : Cert 230 3 0x21090841c61c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c233 : Cert 233 3 0x11890c7241109 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c236 : Cert 236 3 0x10850441c1105 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c239 : Cert 239 3 0x42090c52011cc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c242 : Cert 242 3 0x110904520118b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c245 : Cert 245 3 0x21090422c1106 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c248 : Cert 248 3 0x314a0441ca38f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c251 : Cert 251 3 0x20c7048282107 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c254 : Cert 254 3 0x214a083141087 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c257 : Cert 257 3 0x218a106242187 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c260 : Cert 260 3 0x42091061c3146 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c263 : Cert 263 3 0x20c508624214b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c266 : Cert 266 3 0x110a0c62020c6 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c269 : Cert 269 3 0x61cb084141187 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c272 : Cert 272 3 0x21c90421c20c9 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c275 : Cert 275 3 0x318c04318928b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c278 : Cert 278 3 0x2149044141105 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c281 : Cert 281 3 0x51cc083181109 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c284 : Cert 284 3 0x520c147285188 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c287 : Cert 287 3 0x310c04a2c2146 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c290 : Cert 290 3 0x10c714b3020c5 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c293 : Cert 293 3 0x210508324118b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c296 : Cert 296 3 0x420b0441420c7 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c299 : Cert 299 3 0x21491061c418b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c302 : Cert 302 3 0x108b18c34524c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c305 : Cert 305 3 0x21080431c2187 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c308 : Cert 308 3 0x114810628528c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c311 : Cert 311 3 0x10c7107243147 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c314 : Cert 314 3 0x414904928730d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c317 : Cert 317 3 0x108b146202107 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c320 : Cert 320 3 0x524d0851c10c4 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c323 : Cert 323 3 0x214a0421010ca :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c326 : Cert 326 3 0x10c80852010ca :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c329 : Cert 329 3 0x218a087203188 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c332 : Cert 332 3 0x1085084201086 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c335 : Cert 335 3 0x118a0441c21ca :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c338 : Cert 338 3 0x310b1ca4010c4 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c341 : Cert 341 3 0x520a0422c620a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c344 : Cert 344 3 0x21cb084201087 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c347 : Cert 347 3 0x214610720328b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c350 : Cert 350 3 0x62cd0c6202146 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c353 : Cert 353 3 0x11460c43041c9 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c356 : Cert 356 3 0x720e08a2c724a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c359 : Cert 359 3 0x11070831411c9 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c362 : Cert 362 3 0x31890c52010cd :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c365 : Cert 365 3 0x2109146205189 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c368 : Cert 368 3 0x20c508a2c20c7 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c371 : Cert 371 3 0x21c80872020c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c374 : Cert 374 3 0x51c8042105188 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c377 : Cert 377 3 0x520a1062410c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c380 : Cert 380 3 0x114904214224b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c383 : Cert 383 3 0x2106083301149 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c386 : Cert 386 3 0x310704720518a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c389 : Cert 389 3 0x108604430524a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c392 : Cert 392 3 0x21c80421c628d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c395 : Cert 395 3 0x61cc1061c518b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c398 : Cert 398 3 0x20c50892c2187 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c401 : Cert 401 3 0x52090c424520c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c404 : Cert 404 3 0x20c8088343107 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c407 : Cert 407 3 0x31470831451c9 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c410 : Cert 410 3 0x21470ca30310a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c413 : Cert 413 3 0x21090874061ca :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c416 : Cert 416 3 0x10cf043282149 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c419 : Cert 419 3 0x210520a34414f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c422 : Cert 422 3 0x21c90c524118a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c425 : Cert 425 3 0x518b1072c3107 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c428 : Cert 428 3 0x118e1c828724a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c431 : Cert 431 3 0x314b0c43410c5 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c434 : Cert 434 3 0x41461493052cc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c437 : Cert 437 3 0x20c8187341086 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c440 : Cert 440 3 0x21470482c10c4 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c443 : Cert 443 3 0x418704730118a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c446 : Cert 446 3 0x418b04624218b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c449 : Cert 449 3 0x129008738418b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c452 : Cert 452 3 0x11881063c4146 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c455 : Cert 455 3 0x320b18948218b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c458 : Cert 458 3 0x114908530528d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c461 : Cert 461 3 0x720b146241187 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c464 : Cert 464 3 0x62ce08320d493 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c467 : Cert 467 3 0x214910538118b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c470 : Cert 470 3 0x20cb083183189 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c473 : Cert 473 3 0x4209187303188 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c476 : Cert 476 3 0x11061cf403189 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c479 : Cert 479 3 0x124a1893c41c9 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c482 : Cert 482 3 0x124b106245189 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c485 : Cert 485 3 0x2109148386411 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c488 : Cert 488 3 0x51c91462410c4 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c491 : Cert 491 3 0x314a04418318b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c494 : Cert 494 3 0x21501051c114d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c497 : Cert 497 3 0x518b18928424b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c500 : Cert 500 3 0x414808414118a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c503 : Cert 503 3 0x520c18e3c1083 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c506 : Cert 506 3 0x51880c634528d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c509 : Cert 509 3 0x220a0441831c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c512 : Cert 512 3 0x314720a342148 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c515 : Cert 515 3 0x228c0851c41ce :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c518 : Cert 518 3 0x22cf0883020cb :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c521 : Cert 521 3 0x218d10d3c21c9 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c524 : Cert 524 3 0x1149044181149 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c527 : Cert 527 3 0x11070862c11c9 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c530 : Cert 530 3 0x310a1052831ca :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c533 : Cert 533 3 0x21880451c20c4 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c536 : Cert 536 3 0x1085042283147 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c539 : Cert 539 3 0x428d0c62c414a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c542 : Cert 542 3 0x10c81472c1188 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c545 : Cert 545 3 0x41cd04220620d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c548 : Cert 548 3 0x114e0c440314a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c551 : Cert 551 3 0x310b2504c1109 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c554 : Cert 554 3 0x10c610928720a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c557 : Cert 557 3 0x21c9149385187 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c560 : Cert 560 3 0x210b1072c624b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c563 : Cert 563 3 0x118b0431831ce :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c566 : Cert 566 3 0x61cf1892c2146 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c569 : Cert 569 3 0x214a0c740128c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c572 : Cert 572 3 0x224e10628120c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c575 : Cert 575 3 0x20c80c4343146 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c578 : Cert 578 3 0x11061c9310597 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c581 : Cert 581 3 0x21880421461cd :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c584 : Cert 584 3 0x214708320334e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c587 : Cert 587 3 0x310a10b38118b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c590 : Cert 590 3 0x318d1062420cc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c593 : Cert 593 3 0x108920a2c5209 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c596 : Cert 596 3 0x118724c384146 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c599 : Cert 599 3 0x110c085246209 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c602 : Cert 602 3 0x418f0c41820c6 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c605 : Cert 605 3 0x724c1073c51ca :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c608 : Cert 608 3 0x828b209306353 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c611 : Cert 611 3 0x429304a2c210a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c614 : Cert 614 3 0x32930461c1087 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c617 : Cert 617 3 0x52091082c524a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c620 : Cert 620 3 0x1290146305187 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c623 : Cert 623 3 0x520c1462c928b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c626 : Cert 626 3 0x424c10834314d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c629 : Cert 629 3 0x620e0841c2146 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c632 : Cert 632 3 0x31470421c1089 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c635 : Cert 635 3 0x124e10834428e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c638 : Cert 638 3 0x20ce0c4281146 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c641 : Cert 641 3 0x20cb189281153 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c644 : Cert 644 3 0xb30d1082c518b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c647 : Cert 647 3 0x114b043341105 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c650 : Cert 650 3 0x524b0c6341083 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c653 : Cert 653 3 0x53d108834720a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c656 : Cert 656 3 0x424b047204147 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c659 : Cert 659 3 0x42cc14828210f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c662 : Cert 662 3 0x824b20b38318c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c665 : Cert 665 3 0x31d208728418b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c668 : Cert 668 3 0x114608414310a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c671 : Cert 671 3 0x724a1462c2189 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c674 : Cert 674 3 0x41ca0431841cb :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c677 : Cert 677 3 0x33120c53c3108 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c680 : Cert 680 3 0x10c70c92c9417 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c683 : Cert 683 3 0x10c410b40118b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c686 : Cert 686 3 0x639314c38424a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c689 : Cert 689 3 0x218d0c7283188 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c692 : Cert 692 3 0x73110883c518e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c695 : Cert 695 3 0x831008a5c1109 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c698 : Cert 698 3 0x214604a3c824a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c701 : Cert 701 3 0x11cc0431c2110 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c704 : Cert 704 3 0x82cc1462020c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c707 : Cert 707 3 0x10c408414520f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c710 : Cert 710 3 0x31051c82c430d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c713 : Cert 713 3 0x1107147347291 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c716 : Cert 716 3 0x108504740518a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c719 : Cert 719 3 0x318910624824c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c722 : Cert 722 3 0x520d10a40110f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c725 : Cert 725 3 0x620b044145189 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c728 : Cert 728 3 0x43d00472420c4 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c731 : Cert 731 3 0x21c80c41c2188 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c734 : Cert 734 3 0x620d08720118b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c737 : Cert 737 3 0x84122092c1105 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c740 : Cert 740 3 0x110c0c8241084 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c743 : Cert 743 3 0x51c804b34130d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c746 : Cert 746 3 0x414f1062841cc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c749 : Cert 749 3 0x10cb20d381187 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c752 : Cert 752 3 0x31ca14834328d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c755 : Cert 755 3 0x11871ca38128c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c758 : Cert 758 3 0x518b08324524e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c761 : Cert 761 3 0x939004c3c1083 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c764 : Cert 764 3 0x94d6107243146 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c767 : Cert 767 3 0x61c91114c41c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c770 : Cert 770 3 0x518818f44214e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c773 : Cert 773 3 0x41871ce40620a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c776 : Cert 776 3 0x34131883c738f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c779 : Cert 779 3 0x241110928320a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c782 : Cert 782 3 0x624d0472820c9 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c785 : Cert 785 3 0x31870ca30524a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c788 : Cert 788 3 0x1189042143291 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c791 : Cert 791 3 0x11090c7241106 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c794 : Cert 794 3 0x11090441c120d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c797 : Cert 797 3 0x41890c61c428c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c800 : Cert 800 3 0x934f0472411c9 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c803 : Cert 803 3 0x21c81c928224e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c806 : Cert 806 3 0x20ce0c61c524a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c809 : Cert 809 3 0x828c1882410c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c812 : Cert 812 3 0x110a043282191 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c815 : Cert 815 3 0x520d0882c728c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c818 : Cert 818 3 0x31cc1c94012cd :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c821 : Cert 821 3 0x31890504422cf :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c824 : Cert 824 3 0x118b08a2c418b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c827 : Cert 827 3 0x10c404220728c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c830 : Cert 830 3 0x214d1882c7291 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c833 : Cert 833 3 0x51ce1073020c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c836 : Cert 836 3 0x120c14620224a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c839 : Cert 839 3 0x41460452c218e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c842 : Cert 842 3 0x928e1ca2c720c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c845 : Cert 845 3 0x33510c518720a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c848 : Cert 848 3 0x61d00c92c110b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c851 : Cert 851 3 0x11ca10520528d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c854 : Cert 854 3 0x3293107343147 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c857 : Cert 857 3 0x43d11ca403146 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c860 : Cert 860 3 0x1187085241106 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c863 : Cert 863 3 0x110618a5420c6 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c866 : Cert 866 3 0x531108524634e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c869 : Cert 869 3 0x110c0841c61cb :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c872 : Cert 872 3 0x41cc0431c10cd :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c875 : Cert 875 3 0x414620a2c120c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c878 : Cert 878 3 0x51cf0c524824c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c881 : Cert 881 3 0xc4110452c520b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c884 : Cert 884 3 0x824d04720420f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c887 : Cert 887 3 0x620a2924c4187 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c890 : Cert 890 3 0x61ce04430310a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c893 : Cert 893 3 0x420c1892c620b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c896 : Cert 896 3 0x214c24b3c3147 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c899 : Cert 899 3 0x61cd1472853d2 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c902 : Cert 902 3 0x21cc047209414 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c905 : Cert 905 3 0x228c08b34224f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c908 : Cert 908 3 0x724f0443841c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c911 : Cert 911 3 0x93120451c1188 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c914 : Cert 914 3 0x82cc0c6201084 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c917 : Cert 917 3 0x51c928c34728c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c920 : Cert 920 3 0x518718824624e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c923 : Cert 923 3 0x73d00c430d390 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c926 : Cert 926 3 0x20ca0c724518d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c929 : Cert 929 3 0x424a04310310b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c932 : Cert 932 3 0x5196046401089 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c935 : Cert 935 3 0x414930d3c21c9 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c938 : Cert 938 3 0x11ca1051c318f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c941 : Cert 941 3 0x43910473c118b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c944 : Cert 944 3 0xd5151cb4492cc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c947 : Cert 947 3 0x20c8084145189 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c950 : Cert 950 3 0x72500461ca30d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c953 : Cert 953 3 0x31871882c21ca :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c956 : Cert 956 3 0x424d189284146 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c959 : Cert 959 3 0x824e0c930828d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c962 : Cert 962 3 0x110618950520f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c965 : Cert 965 3 0x32141c930210f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c968 : Cert 968 3 0x21cb10a2c2149 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c971 : Cert 971 3 0x418d24b381086 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c974 : Cert 974 3 0x6291044347209 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c977 : Cert 977 3 0x11880432420c6 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c980 : Cert 980 3 0x21871463061c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c983 : Cert 983 3 0x21080c960310a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c986 : Cert 986 3 0x108830d401083 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c989 : Cert 989 3 0x324a1cc3c210a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c992 : Cert 992 3 0x625304828d3d1 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c995 : Cert 995 3 0x318c0482c230f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c998 : Cert 998 3 0x310514b38214b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1001 : Cert 1001 3 0x320d0831410c5 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1004 : Cert 1004 3 0x310508830724a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1007 : Cert 1007 3 0x210b2114c10c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1010 : Cert 1010 3 0x1089107281084 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1013 : Cert 1013 3 0x10cc042446209 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1016 : Cert 1016 3 0x528c04424318f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1019 : Cert 1019 3 0x10850493c120a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1022 : Cert 1022 3 0x11930c838730e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1025 : Cert 1025 3 0x630d10e4c1149 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1028 : Cert 1028 3 0x11070c8241149 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1031 : Cert 1031 3 0x214c0cf5420cc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1034 : Cert 1034 3 0x118a14630628d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1037 : Cert 1037 3 0x21050873421cc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1040 : Cert 1040 3 0x10d004520828f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1043 : Cert 1043 3 0x624d2d14c61ca :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1046 : Cert 1046 3 0x21cf083182148 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1049 : Cert 1049 3 0xa30d08944314b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1052 : Cert 1052 3 0x414e0492811c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1055 : Cert 1055 3 0x424e0422c518f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1058 : Cert 1058 3 0x51cf04318734e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1061 : Cert 1061 3 0x218b0421410ca :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1064 : Cert 1064 3 0x324a1472092cd :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1067 : Cert 1067 3 0x84120c83c824d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1070 : Cert 1070 3 0x825314728b38f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1073 : Cert 1073 3 0x538f0c41c318c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1076 : Cert 1076 3 0x11061c9283188 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1079 : Cert 1079 3 0x23901893c5391 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1082 : Cert 1082 3 0x21050874062ce :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1085 : Cert 1085 3 0x31c810928210a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1088 : Cert 1088 3 0x108804840a556 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1091 : Cert 1091 3 0x118714b30528c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1094 : Cert 1094 3 0x63d8084143105 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1097 : Cert 1097 3 0x12501cf4832cd :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1100 : Cert 1100 3 0x328b107244146 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1103 : Cert 1103 3 0x128f18954418d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1106 : Cert 1106 3 0x31c828b5c32d0 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1109 : Cert 1109 3 0x41871893c3391 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1112 : Cert 1112 3 0x629314930620f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1115 : Cert 1115 3 0x428c0841433d2 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1118 : Cert 1118 3 0x624d0852c51c9 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1121 : Cert 1121 3 0x31ce04d40524c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1124 : Cert 1124 3 0xd4550c83c41c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1127 : Cert 1127 3 0x51880431c20c9 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1130 : Cert 1130 3 0x110604628328b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1133 : Cert 1133 3 0x210914824418b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1136 : Cert 1136 3 0x310714c442109 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1139 : Cert 1139 3 0x31cc1072c530d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1142 : Cert 1142 3 0x724b0421c624c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1145 : Cert 1145 3 0x31870c9408310 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1148 : Cert 1148 3 0x110d0d15062d7 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1151 : Cert 1151 3 0x230e0833ca34f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1154 : Cert 1154 3 0x830d046341089 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1157 : Cert 1157 3 0x528e0442031c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1160 : Cert 1160 3 0xb41208b3422cf :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1163 : Cert 1163 3 0x118824c44128b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1166 : Cert 1166 3 0x21cc1c934724a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1169 : Cert 1169 3 0x114624b30420d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1172 : Cert 1172 3 0x224a14e44214f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1175 : Cert 1175 3 0x10cb0c92c42cc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1178 : Cert 1178 3 0x31061883c128b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1181 : Cert 1181 3 0x528b0cb3c62d1 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1184 : Cert 1184 3 0x518a0833020c5 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1187 : Cert 1187 3 0x10c810d38420d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1190 : Cert 1190 3 0x72090461c5192 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1193 : Cert 1193 3 0x518d30e3c224a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1196 : Cert 1196 3 0x524a08824b3d1 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1199 : Cert 1199 3 0x51cc1893c21d0 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1202 : Cert 1202 3 0x518d08420210d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1205 : Cert 1205 3 0x118f28c341084 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1208 : Cert 1208 3 0x51c90c430628b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1211 : Cert 1211 3 0x21490872011ce :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1214 : Cert 1214 3 0x965b107344149 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1217 : Cert 1217 3 0x628c28e444209 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1220 : Cert 1220 3 0x141224e3c424a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1223 : Cert 1223 3 0x42d11c9301188 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1226 : Cert 1226 3 0x61c828d409454 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1229 : Cert 1229 3 0x42cf04a38218f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1232 : Cert 1232 3 0x62ce0c62c2299 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1235 : Cert 1235 3 0x418a1072c824d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1238 : Cert 1238 3 0x51d104324128c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1241 : Cert 1241 3 0x13d028d3c518d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1244 : Cert 1244 3 0x528b046347390 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1247 : Cert 1247 3 0x33510c53c534f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1250 : Cert 1250 3 0x114914a34a34f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1253 : Cert 1253 3 0x720910a4c928b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1256 : Cert 1256 3 0x41891cb38279f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1259 : Cert 1259 3 0x11070c83c620b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1262 : Cert 1262 3 0x20c50c7282107 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1265 : Cert 1265 3 0x21491ca3472cc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1268 : Cert 1268 3 0x53d020a44108c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1271 : Cert 1271 3 0x62101c940628d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1274 : Cert 1274 3 0x828b04a2c434f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1277 : Cert 1277 3 0x32101d044a2d2 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1280 : Cert 1280 3 0x645614b3051cc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1283 : Cert 1283 3 0x124a14728324c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1286 : Cert 1286 3 0x64170461c624f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1289 : Cert 1289 3 0x42090c4281210 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1292 : Cert 1292 3 0x220918938128c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1295 : Cert 1295 3 0xa35208e3c114a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1298 : Cert 1298 3 0x224e14b38318f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1301 : Cert 1301 3 0x831004634128b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1304 : Cert 1304 3 0x720b3d054f454 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1307 : Cert 1307 3 0x20c81082c930e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1310 : Cert 1310 3 0x238f24c3832cd :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1313 : Cert 1313 3 0x210c1882c6212 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1316 : Cert 1316 3 0x52cc0cc343188 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1319 : Cert 1319 3 0x130d0c93041c9 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1322 : Cert 1322 3 0x114c09044320a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1325 : Cert 1325 3 0x218a08930324c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1328 : Cert 1328 3 0x118b0852c32d5 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1331 : Cert 1331 3 0x20cb1c9284147 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1334 : Cert 1334 3 0x20c80441c430d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1337 : Cert 1337 3 0x418f0c524128c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1340 : Cert 1340 3 0x724f085189290 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1343 : Cert 1343 3 0x11460463c418a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1346 : Cert 1346 3 0x31c91c92820c6 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1349 : Cert 1349 3 0x42cf04428428e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1352 : Cert 1352 3 0x3107045286391 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1355 : Cert 1355 3 0x118e0c6201108 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1358 : Cert 1358 3 0x20c5087204354 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1361 : Cert 1361 3 0x214904b34218b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1364 : Cert 1364 3 0x1559b1082c31c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1367 : Cert 1367 3 0x41491493c2146 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1370 : Cert 1370 3 0x324d10928314a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1373 : Cert 1373 3 0x11ca0854c22cf :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1376 : Cert 1376 3 0x318710a30a493 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1379 : Cert 1379 3 0x61d22cd38220f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1382 : Cert 1382 3 0x114b0c428224a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1385 : Cert 1385 3 0x728d0c73061c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1388 : Cert 1388 3 0xb4531094c520b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1391 : Cert 1391 3 0x214c14f441083 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1394 : Cert 1394 3 0x1412146389351 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1397 : Cert 1397 3 0x22922cc54320d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1400 : Cert 1400 3 0x630f0cc5810c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1403 : Cert 1403 3 0x828f1492c22cc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1406 : Cert 1406 3 0x634e10724108d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1409 : Cert 1409 3 0xb3990c4405312 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1412 : Cert 1412 3 0x10cd4135041cc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1415 : Cert 1415 3 0x420918928118a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1418 : Cert 1418 3 0x318c1093c20c5 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1421 : Cert 1421 3 0x528f107342109 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1424 : Cert 1424 3 0x314b1094c218b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1427 : Cert 1427 3 0x518b0c4308452 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1430 : Cert 1430 3 0x628b08320110b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1433 : Cert 1433 3 0x928f107201106 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1436 : Cert 1436 3 0xb3161061c10cb :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1439 : Cert 1439 3 0x10c51cd38430d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1442 : Cert 1442 3 0x1110045402109 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1445 : Cert 1445 3 0x10cb14638328d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1448 : Cert 1448 3 0x331020b5020cb :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1451 : Cert 1451 3 0x529a1482410ce :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1454 : Cert 1454 3 0x210920944118b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1457 : Cert 1457 3 0x93903535411c9 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1460 : Cert 1460 3 0x214d0c530724d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1463 : Cert 1463 3 0x21120c9305190 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1466 : Cert 1466 3 0x214908534328b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1469 : Cert 1469 3 0x10c704520e494 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1472 : Cert 1472 3 0xa2d114b38110b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1475 : Cert 1475 3 0x52910c82c838f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1478 : Cert 1478 3 0x228b08a2cc3d1 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1481 : Cert 1481 3 0x34150472c118d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1484 : Cert 1484 3 0x928d0ca5841cb :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1487 : Cert 1487 3 0x10ce18824220e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1490 : Cert 1490 3 0x834e08524734e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1493 : Cert 1493 3 0x72d524c344291 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1496 : Cert 1496 3 0xa2d130f4042cd :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1499 : Cert 1499 3 0x2146044245310 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1502 : Cert 1502 3 0x20c810528114c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1505 : Cert 1505 3 0x228b0852c4188 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1508 : Cert 1508 3 0x419128c4893d2 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1511 : Cert 1511 3 0x124e0c928520f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1514 : Cert 1514 3 0x241118a3461d0 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1517 : Cert 1517 3 0x41460c638628d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1520 : Cert 1520 3 0xa2d20422c328d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1523 : Cert 1523 3 0x32520c41c13d0 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1526 : Cert 1526 3 0x74520c52c1188 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1529 : Cert 1529 3 0x824d0cc48128b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1532 : Cert 1532 3 0x720e1d264d516 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1535 : Cert 1535 3 0x114e08654c351 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1538 : Cert 1538 3 0x92ce18c441086 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1541 : Cert 1541 3 0x120e08e3c1084 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1544 : Cert 1544 3 0x520a14f4811cb :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1547 : Cert 1547 3 0x211104348214c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1550 : Cert 1550 3 0x231320c50320f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1553 : Cert 1553 3 0x520a04738624b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1556 : Cert 1556 3 0x31890c9385251 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1559 : Cert 1559 3 0x10cc0852031c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1562 : Cert 1562 3 0x41ca1c93021ca :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1565 : Cert 1565 3 0x31c804318228d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1568 : Cert 1568 3 0x41870421c7295 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1571 : Cert 1571 3 0x9312088243291 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1574 : Cert 1574 3 0x2254050445209 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1577 : Cert 1577 3 0x5187189405454 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1580 : Cert 1580 3 0xd5180842831c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1583 : Cert 1583 3 0x31cb35354230e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1586 : Cert 1586 3 0x73521ca3c524b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1589 : Cert 1589 3 0x528f1c8343210 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1592 : Cert 1592 3 0x11ca0424051cc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1595 : Cert 1595 3 0x20ce14b441092 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1598 : Cert 1598 3 0x12ce0852831cd :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1601 : Cert 1601 3 0x12ce04228318c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1604 : Cert 1604 3 0x238f1061c8311 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1607 : Cert 1607 3 0xc35304d3c82cf :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1610 : Cert 1610 3 0x118b1cd48314b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1613 : Cert 1613 3 0x828b0c63cb51e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1616 : Cert 1616 3 0x114604528310d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1619 : Cert 1619 3 0xa30d0c8241191 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1622 : Cert 1622 3 0x52cd08930a38f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1625 : Cert 1625 3 0x11920452c318c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1628 : Cert 1628 3 0x72500842824d9 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1631 : Cert 1631 3 0x20ca0cf4461ca :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1634 : Cert 1634 3 0x321024a3c1084 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1637 : Cert 1637 3 0x111020d441190 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1640 : Cert 1640 3 0x624a107441147 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1643 : Cert 1643 3 0x530e04948a3d4 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1646 : Cert 1646 3 0x1352390501150 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1649 : Cert 1649 3 0x83521c844124b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1652 : Cert 1652 3 0x52500c8308251 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1655 : Cert 1655 3 0x518828f4c9396 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1658 : Cert 1658 3 0x111204a445191 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1661 : Cert 1661 3 0x42141cd549291 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1664 : Cert 1664 3 0x430f14c446251 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1667 : Cert 1667 3 0xa4550c948d452 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1670 : Cert 1670 3 0x31051ca602146 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1673 : Cert 1673 3 0x21cf20b3ca2cc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1676 : Cert 1676 3 0x825108420530e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1679 : Cert 1679 3 0x220c0862c1109 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1682 : Cert 1682 3 0x310a08d38720f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1685 : Cert 1685 3 0xb34f2ce4ca358 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1688 : Cert 1688 3 0x52d00c430620f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1691 : Cert 1691 3 0x1149714d381150 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1694 : Cert 1694 3 0x318f24c382148 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1697 : Cert 1697 3 0x728c1082c928b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1700 : Cert 1700 3 0x5598351588251 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1703 : Cert 1703 3 0x21880cb3820c5 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1706 : Cert 1706 3 0x430f30e546453 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1709 : Cert 1709 3 0x210508444328d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1712 : Cert 1712 3 0x41870c518530f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1715 : Cert 1715 3 0x82cd045346351 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1718 : Cert 1718 3 0xa3910c7309391 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1721 : Cert 1721 3 0x3352251504188 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1724 : Cert 1724 3 0x214d20e3c11d1 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1727 : Cert 1727 3 0x63d614a2c3108 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1730 : Cert 1730 3 0xa2ce08428134f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1733 : Cert 1733 3 0x628b0424c2188 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1736 : Cert 1736 3 0x10881c93c6393 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1739 : Cert 1739 3 0x311404228224a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1742 : Cert 1742 3 0x249304d48524f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1745 : Cert 1745 3 0x93163d24c41c9 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1748 : Cert 1748 3 0x238f1cb5011c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1751 : Cert 1751 3 0x10c708318238f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1754 : Cert 1754 3 0x21460c4186453 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1757 : Cert 1757 3 0x114e08518838f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1760 : Cert 1760 3 0x1155928c3420c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1763 : Cert 1763 3 0xe3d130d4c9391 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1766 : Cert 1766 3 0x51990c75820ca :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1769 : Cert 1769 3 0x518d10c3c23d1 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1772 : Cert 1772 3 0x424d1093c20d1 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1775 : Cert 1775 3 0x934f0c928724a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1778 : Cert 1778 3 0x939645b785187 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1781 : Cert 1781 3 0x63940cd402190 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1784 : Cert 1784 3 0x635418a346557 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1787 : Cert 1787 3 0x82cf30f481414 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1790 : Cert 1790 3 0x339104d3c1106 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1793 : Cert 1793 3 0x214a0d254214f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1796 : Cert 1796 3 0x92cd0c620524c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1799 : Cert 1799 3 0x1391085586212 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1802 : Cert 1802 3 0x11060ca3c21ca :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1805 : Cert 1805 3 0x424c046342146 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1808 : Cert 1808 3 0x314e106249413 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1811 : Cert 1811 3 0x145561463021d0 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1814 : Cert 1814 3 0x14971072c2146 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1817 : Cert 1817 3 0x518d34f40620d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1820 : Cert 1820 3 0x1212085445187 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1823 : Cert 1823 3 0x31890451c418b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1826 : Cert 1826 3 0xa3533545832d2 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1829 : Cert 1829 3 0x42cf1ca3820c4 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1832 : Cert 1832 3 0x114934e447352 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1835 : Cert 1835 3 0x24550842c330e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1838 : Cert 1838 3 0x22951061c2146 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1841 : Cert 1841 3 0x824d1ca30b359 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1844 : Cert 1844 3 0x224a14b404619 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1847 : Cert 1847 3 0x724e0cd40230e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1850 : Cert 1850 3 0x63500443c20c6 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1853 : Cert 1853 3 0x634f28b34c3d2 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1856 : Cert 1856 3 0x73d00c44c424b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1859 : Cert 1859 3 0xc5d904b34628d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1862 : Cert 1862 3 0x124b413502252 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1865 : Cert 1865 3 0x210c0c4347311 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1868 : Cert 1868 3 0x31060482c51c9 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1871 : Cert 1871 3 0x931308528530f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1874 : Cert 1874 3 0x424d089443114 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1877 : Cert 1877 3 0x320d08518720c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1880 : Cert 1880 3 0x118904f4c210f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1883 : Cert 1883 3 0x9294043189290 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1886 : Cert 1886 3 0x23511873c538f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1889 : Cert 1889 3 0x52090463c420d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1892 : Cert 1892 3 0xa2cc1c84c11c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1895 : Cert 1895 3 0x124c08b68520f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1898 : Cert 1898 3 0x10860463421ca :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1901 : Cert 1901 3 0x530e04a2d361a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1904 : Cert 1904 3 0x624a14d4012cc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1907 : Cert 1907 3 0xe4d5107204190 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1910 : Cert 1910 3 0xa3d40472cb352 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1913 : Cert 1913 3 0x624a045384251 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1916 : Cert 1916 3 0x11881c940a2d2 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1919 : Cert 1919 3 0x20c50832c320d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1922 : Cert 1922 3 0xf41218f40f417 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1925 : Cert 1925 3 0x21080454c4297 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1928 : Cert 1928 3 0x2147147287411 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1931 : Cert 1931 3 0x634e0c62061d0 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1934 : Cert 1934 3 0x128f20a38110c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1937 : Cert 1937 3 0x1085085481310 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1940 : Cert 1940 3 0x624f1ca507456 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1943 : Cert 1943 3 0x51ce4966c124b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1946 : Cert 1946 3 0x424a30d4862d4 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1949 : Cert 1949 3 0xe3d124d5431ca :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1952 : Cert 1952 3 0x22d008318638f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1955 : Cert 1955 3 0x63101483463d7 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1958 : Cert 1958 3 0x23d114b381147 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1961 : Cert 1961 3 0x31870831421c9 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1964 : Cert 1964 3 0x425614728524d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1967 : Cert 1967 3 0x11cf39364314b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1970 : Cert 1970 3 0x12cc1055021ca :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1973 : Cert 1973 3 0x328b1c9301156 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1976 : Cert 1976 3 0x620b1072514d9 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1979 : Cert 1979 3 0x61c80c8244556 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1982 : Cert 1982 3 0x52cd0854c224e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1985 : Cert 1985 3 0xe41410a5441c9 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1988 : Cert 1988 3 0x118920e5c108a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1991 : Cert 1991 3 0x5250083184251 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1994 : Cert 1994 3 0xf4950c72820c5 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c1997 : Cert 1997 3 0x42cf08c3c128e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2000 : Cert 2000 3 0xb55604928628d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2003 : Cert 2003 3 0x73111c838828c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2006 : Cert 2006 3 0xd5da2ce3c724a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2009 : Cert 2009 3 0x43d10cb445192 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2012 : Cert 2012 3 0x61c90841443d3 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2015 : Cert 2015 3 0xa30d1cf54118d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2018 : Cert 2018 3 0x42520875031d4 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2021 : Cert 2021 3 0x230d111501393 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2024 : Cert 2024 3 0x329224c4c98e8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2027 : Cert 2027 3 0x41cc20944328b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2030 : Cert 2030 3 0x218708348230d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2033 : Cert 2033 3 0x420904b40520b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2036 : Cert 2036 3 0x62d00d24c930f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2039 : Cert 2039 3 0x52cd0421c828c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2042 : Cert 2042 3 0x734f107247210 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2045 : Cert 2045 3 0x10830cb304187 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2048 : Cert 2048 3 0x834f3d354d393 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2051 : Cert 2051 3 0x635508414518d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2054 : Cert 2054 3 0x330d085208454 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2057 : Cert 2057 3 0xa30e0c7307411 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2060 : Cert 2060 3 0x20d00444c324b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2063 : Cert 2063 3 0x22cd08944418a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2066 : Cert 2066 3 0x729220d4411d2 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2069 : Cert 2069 3 0x314b30d4c8252 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2072 : Cert 2072 3 0xd3d214b34328d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2075 : Cert 2075 3 0x438f2ce4041c9 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2078 : Cert 2078 3 0x10c41cd3c5190 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2081 : Cert 2081 3 0xa2d508720928b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2084 : Cert 2084 3 0x41480c8241084 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2087 : Cert 2087 3 0x731814b48430d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2090 : Cert 2090 3 0x73d1149301109 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2093 : Cert 2093 3 0x110f1c83473d0 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2096 : Cert 2096 3 0x1352046242113 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2099 : Cert 2099 3 0x959910744930f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2102 : Cert 2102 3 0x93d32d050130d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2105 : Cert 2105 3 0x22910c63412cd :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2108 : Cert 2108 3 0x624c045283155 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2111 : Cert 2111 3 0x10861cd40124d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2114 : Cert 2114 3 0x551904a2ce455 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2117 : Cert 2117 3 0x228b14d38b418 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2120 : Cert 2120 3 0xa3500925c6391 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2123 : Cert 2123 3 0xe45808d3832ce :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2126 : Cert 2126 3 0x1257187246458 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2129 : Cert 2129 3 0x518d08b3831cd :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2132 : Cert 2132 3 0x23571166011cc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2135 : Cert 2135 3 0xb34f24c3ca453 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2138 : Cert 2138 3 0x141204438224d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2141 : Cert 2141 3 0x328b0893c10d0 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2144 : Cert 2144 3 0x61cc28e4031cd :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2147 : Cert 2147 3 0x22511484020c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2150 : Cert 2150 3 0x735808c3810ca :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2153 : Cert 2153 3 0x824a147284351 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2156 : Cert 2156 3 0x929304438738f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2159 : Cert 2159 3 0x11073997c2106 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2162 : Cert 2162 3 0x738f1c930324f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2165 : Cert 2165 3 0x41cd1892c210a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2168 : Cert 2168 3 0xd3910863c324b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2171 : Cert 2171 3 0x420f044184187 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2174 : Cert 2174 3 0x120f0474c224a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2177 : Cert 2177 3 0x21c8147283107 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2180 : Cert 2180 3 0x31091cc488397 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2183 : Cert 2183 3 0x310914a2c12cd :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2186 : Cert 2186 3 0x531104b583390 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2189 : Cert 2189 3 0x419304b507213 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2192 : Cert 2192 3 0x934f088383148 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2195 : Cert 2195 3 0x214610d390597 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2198 : Cert 2198 3 0x53d43d1543105 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2201 : Cert 2201 3 0x518e0833c1087 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2204 : Cert 2204 3 0x824e1073811cb :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2207 : Cert 2207 3 0x828f19054414d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2210 : Cert 2210 3 0x210b0ce5093d2 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2213 : Cert 2213 3 0x31070c51844d4 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2216 : Cert 2216 3 0x11150c43c21d8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2219 : Cert 2219 3 0x64110c630b316 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2222 : Cert 2222 3 0x54d508644124b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2225 : Cert 2225 3 0x824e1d04c4209 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2228 : Cert 2228 3 0x12581c844318c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2231 : Cert 2231 3 0x628f1114c5454 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2234 : Cert 2234 3 0x51882d1501187 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2237 : Cert 2237 3 0x31c90cd402107 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2240 : Cert 2240 3 0x61ca1093411d7 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2243 : Cert 2243 3 0xb31628b3423db :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2246 : Cert 2246 3 0x310914a2c63d7 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2249 : Cert 2249 3 0xd4130461c118a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2252 : Cert 2252 3 0x224a08e4c524c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2255 : Cert 2255 3 0xf413189382353 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2258 : Cert 2258 3 0x110c18a40524a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2261 : Cert 2261 3 0x928c0c724730e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2264 : Cert 2264 3 0xa3500c72421cf :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2267 : Cert 2267 3 0x728f0874c8452 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2270 : Cert 2270 3 0x92950cd4c1147 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2273 : Cert 2273 3 0x130f0d04ca313 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2276 : Cert 2276 3 0x73910842821ca :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2279 : Cert 2279 3 0x44940843474d4 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2282 : Cert 2282 3 0x315110d5022d2 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2285 : Cert 2285 3 0x63d0084142188 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2288 : Cert 2288 3 0x5197107247411 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2291 : Cert 2291 3 0x320a1052c228d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2294 : Cert 2294 3 0x128f0422ca455 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2297 : Cert 2297 3 0x11900cd3c4146 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2300 : Cert 2300 3 0x120f2093c41cb :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2303 : Cert 2303 3 0x20c5147201250 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2306 : Cert 2306 3 0x25570872c23d2 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2309 : Cert 2309 3 0x110708520828c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2312 : Cert 2312 3 0x62cd1cc484193 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2315 : Cert 2315 3 0x21110874c43d1 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2318 : Cert 2318 3 0x52cd0841c5192 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2321 : Cert 2321 3 0x20d02cc5452d8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2324 : Cert 2324 3 0x728d14838b34f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2327 : Cert 2327 3 0x33d20893c2311 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2330 : Cert 2330 3 0x828b2ce3c114f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2333 : Cert 2333 3 0x72140c63883d2 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2336 : Cert 2336 3 0x93d008434828f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2339 : Cert 2339 3 0x104980c62c20ca :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2342 : Cert 2342 3 0xe69b0955c41d1 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2345 : Cert 2345 3 0x228b3d04882cc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2348 : Cert 2348 3 0x44d52507c11c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2351 : Cert 2351 3 0xa3d10945c220c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2354 : Cert 2354 3 0x114918b3062ce :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2357 : Cert 2357 3 0x311004d48824a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2360 : Cert 2360 3 0x628d2093c8293 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2363 : Cert 2363 3 0x53950c82441c9 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2366 : Cert 2366 3 0x82cd0cb3c6350 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2369 : Cert 2369 3 0x1149418b30728e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2372 : Cert 2372 3 0xd41814e4411c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2375 : Cert 2375 3 0x72921051c2209 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2378 : Cert 2378 3 0x310c0c958724d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2381 : Cert 2381 3 0x52cd0c5182312 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2384 : Cert 2384 3 0x124b0431814d5 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2387 : Cert 2387 3 0xa31f04d5861c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2390 : Cert 2390 3 0x335f0c52421d0 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2393 : Cert 2393 3 0x72111493843d3 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2396 : Cert 2396 3 0xb34f11158b312 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2399 : Cert 2399 3 0xd3d545350134f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2402 : Cert 2402 3 0x63970882c9497 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2405 : Cert 2405 3 0x245314c385391 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2408 : Cert 2408 3 0x52cf28b444197 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2411 : Cert 2411 3 0x118b04d44108c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2414 : Cert 2414 3 0x51971482c519c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2417 : Cert 2417 3 0x64161976863d8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2420 : Cert 2420 3 0x93101082c1150 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2423 : Cert 2423 3 0x225319054b413 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2426 : Cert 2426 3 0x824a146203114 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2429 : Cert 2429 3 0x428c28b347396 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2432 : Cert 2432 3 0x939304641359d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2435 : Cert 2435 3 0x31090892c2192 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2438 : Cert 2438 3 0x51cc14b30324b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2441 : Cert 2441 3 0x434f0872c2190 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2444 : Cert 2444 3 0x63522945c318b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2447 : Cert 2447 3 0xe3d110a544351 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2450 : Cert 2450 3 0x310c0c42820c4 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2453 : Cert 2453 3 0x418735054b395 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2456 : Cert 2456 3 0x125173d150314c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2459 : Cert 2459 3 0xa4930451c41d1 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2462 : Cert 2462 3 0x3105087448356 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2465 : Cert 2465 3 0x23920421032cc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2468 : Cert 2468 3 0x424a2d068128c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2471 : Cert 2471 3 0x625304330318f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2474 : Cert 2474 3 0x20d124b30134f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2477 : Cert 2477 3 0x41cc088246453 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2480 : Cert 2480 3 0x61cb30d402154 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2483 : Cert 2483 3 0x31cc28c3422cc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2486 : Cert 2486 3 0x9357043309393 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2489 : Cert 2489 3 0xc419147207292 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2492 : Cert 2492 3 0x220d1cf48b3d5 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2495 : Cert 2495 3 0x210c04330728f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2498 : Cert 2498 3 0x120e24c3441c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2501 : Cert 2501 3 0x31ca1cc3c5556 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2504 : Cert 2504 3 0x32d110a486213 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2507 : Cert 2507 3 0x334e04420120d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2510 : Cert 2510 3 0x755d10744e3d3 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2513 : Cert 2513 3 0x51c80c73011cb :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2516 : Cert 2516 3 0x23520443821ca :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2519 : Cert 2519 3 0x10d434f7c23d0 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2522 : Cert 2522 3 0x418f3915c5290 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2525 : Cert 2525 3 0x324a10d385187 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2528 : Cert 2528 3 0x314e045504253 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2531 : Cert 2531 3 0x10ca356681086 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2534 : Cert 2534 3 0x9295413603153 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2537 : Cert 2537 3 0x324a18b3862d4 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2540 : Cert 2540 3 0x728d1c82c42cc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2543 : Cert 2543 3 0x10d0194549453 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2546 : Cert 2546 3 0xd3940ca585191 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2549 : Cert 2549 3 0xa3110431c524a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2552 : Cert 2552 3 0x62910843420dc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2555 : Cert 2555 3 0x745230f402189 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2558 : Cert 2558 3 0x10c90c52c1212 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2561 : Cert 2561 3 0xa2cc14b3411cf :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2564 : Cert 2564 3 0x21cb390641109 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2567 : Cert 2567 3 0x93160852011c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2570 : Cert 2570 3 0x630d25048e3d2 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2573 : Cert 2573 3 0x32520441432cc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2576 : Cert 2576 3 0x31cf1cc581087 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2579 : Cert 2579 3 0xc39a08b381197 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2582 : Cert 2582 3 0xc4d914624f4d6 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2585 : Cert 2585 3 0xa3171cd44318e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2588 : Cert 2588 3 0x108528b74120d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2591 : Cert 2591 3 0x92d314c3d4598 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2594 : Cert 2594 3 0x328d09160c34e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2597 : Cert 2597 3 0x641128b347210 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2600 : Cert 2600 3 0x118b0c62c734e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2603 : Cert 2603 3 0x53931063c7212 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2606 : Cert 2606 3 0x22cf04228824e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2609 : Cert 2609 3 0xa45b1124c9291 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2612 : Cert 2612 3 0x10cd24c386395 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2615 : Cert 2615 3 0x134f1c844318f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2618 : Cert 2618 3 0x110d04a44d3d4 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2621 : Cert 2621 3 0x124e0c52c11c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2624 : Cert 2624 3 0x215211350428f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2627 : Cert 2627 3 0x624d0cf40b454 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2630 : Cert 2630 3 0x31530c830728b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2633 : Cert 2633 3 0xe55914b50f452 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2636 : Cert 2636 3 0x10ca10624a2d2 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2639 : Cert 2639 3 0x730d24b5c834f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2642 : Cert 2642 3 0xa30d28d404251 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2645 : Cert 2645 3 0x928c0473ca2d2 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2648 : Cert 2648 3 0x535120950120f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2651 : Cert 2651 3 0x211110b444147 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2654 : Cert 2654 3 0x52d310534d414 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2657 : Cert 2657 3 0x10494083182515 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2660 : Cert 2660 3 0x730e08e445314 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2663 : Cert 2663 3 0x10864d56c1086 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2666 : Cert 2666 3 0x6493042383108 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2669 : Cert 2669 3 0x51cf28d4c2112 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2672 : Cert 2672 3 0x42cf2125011d2 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2675 : Cert 2675 3 0x62110c740928d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2678 : Cert 2678 3 0x424f1063c518f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2681 : Cert 2681 3 0x118b0c538a2d2 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2684 : Cert 2684 3 0x218d04220330e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2687 : Cert 2687 3 0x519618a547354 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2690 : Cert 2690 3 0x72d420a38324c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2693 : Cert 2693 3 0x31cb08930314a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2696 : Cert 2696 3 0x31da0443cc3d1 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2699 : Cert 2699 3 0x528c0c95dd7a0 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2702 : Cert 2702 3 0x724c18a3c65e1 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2705 : Cert 2705 3 0x418949564528c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2708 : Cert 2708 3 0x10c70c928224c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2711 : Cert 2711 3 0x72cc1cc54b3d0 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2714 : Cert 2714 3 0x31963da78720c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2717 : Cert 2717 3 0x24940451c320e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2720 : Cert 2720 3 0x5187188241499 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2723 : Cert 2723 3 0x2455044485189 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2726 : Cert 2726 3 0x51d50454c118a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2729 : Cert 2729 3 0x22cf2cc48314b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2732 : Cert 2732 3 0x41491c84c8313 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2735 : Cert 2735 3 0x11510434082cc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2738 : Cert 2738 3 0x318a14930f4d7 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2741 : Cert 2741 3 0x72110421c4146 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2744 : Cert 2744 3 0x21c91472ca493 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2747 : Cert 2747 3 0x114960cf5c62cf :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2750 : Cert 2750 3 0x210f0c4281292 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2753 : Cert 2753 3 0x61cd30e3c1087 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2756 : Cert 2756 3 0x415131760228d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2759 : Cert 2759 3 0x31cc1da745310 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2762 : Cert 2762 3 0x220918a3012d0 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2765 : Cert 2765 3 0x5196083303290 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2768 : Cert 2768 3 0x10c814624f4d9 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2771 : Cert 2771 3 0x1465e10520530d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2774 : Cert 2774 3 0x20c70853c20dc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2777 : Cert 2777 3 0x9454146251556 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2780 : Cert 2780 3 0x929629b704352 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2783 : Cert 2783 3 0xa3d23d574620c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2786 : Cert 2786 3 0x24150d24c524d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2789 : Cert 2789 3 0x51cf14a2c830e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2792 : Cert 2792 3 0x424b0c42421cc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2795 : Cert 2795 3 0x119304720420a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2798 : Cert 2798 3 0x63911493c5394 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2801 : Cert 2801 3 0xd4120ce482250 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2804 : Cert 2804 3 0x624c08860518b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2807 : Cert 2807 3 0x108b04d3c51ca :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2810 : Cert 2810 3 0x61d01c9289297 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2813 : Cert 2813 3 0x21cc1054461cd :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2816 : Cert 2816 3 0x124f1ca3084d5 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2819 : Cert 2819 3 0x419010d44518a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2822 : Cert 2822 3 0xa38f4535c3452 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2825 : Cert 2825 3 0x629314a345317 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2828 : Cert 2828 3 0xd3d110624420d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2831 : Cert 2831 3 0x84550526c524b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2834 : Cert 2834 3 0x214714d50734f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2837 : Cert 2837 3 0x72d4044503211 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2840 : Cert 2840 3 0xf41a1082c93d4 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2843 : Cert 2843 3 0x124a0505420c7 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2846 : Cert 2846 3 0x120f24a3443d7 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2849 : Cert 2849 3 0x11ca04258a411 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2852 : Cert 2852 3 0xa311048385457 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2855 : Cert 2855 3 0x22cd0cd3c5217 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2858 : Cert 2858 3 0x628f2d4747251 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2861 : Cert 2861 3 0x10d010d38a414 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2864 : Cert 2864 3 0x21c904334f455 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2867 : Cert 2867 3 0x118814728a34f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2870 : Cert 2870 3 0x21552125412cc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2873 : Cert 2873 3 0x24140c634c38f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2876 : Cert 2876 3 0xe3d0107281150 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2879 : Cert 2879 3 0x210b18a347251 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2882 : Cert 2882 3 0x415a30d4082d4 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2885 : Cert 2885 3 0x414624e5062cd :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2888 : Cert 2888 3 0x639118e54110b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2891 : Cert 2891 3 0x21db0cc48a3d0 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2894 : Cert 2894 3 0x119d1cc3c9390 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2897 : Cert 2897 3 0x129318928928e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2900 : Cert 2900 3 0x928e0832ca2d8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2903 : Cert 2903 3 0x210b18f6c220f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2906 : Cert 2906 3 0xa35304e4463dd :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2909 : Cert 2909 3 0xd3d2046484597 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2912 : Cert 2912 3 0x10cb047342250 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2915 : Cert 2915 3 0x43d00422851d2 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2918 : Cert 2918 3 0x52531894c7354 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2921 : Cert 2921 3 0x518b1cc5843d4 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2924 : Cert 2924 3 0x13940c430110c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2927 : Cert 2927 3 0x62552d560220b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2930 : Cert 2930 3 0x61ce048341109 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2933 : Cert 2933 3 0x730d08e3cd38f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2936 : Cert 2936 3 0x234f1882c20c5 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2939 : Cert 2939 3 0x1149728d50545e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2942 : Cert 2942 3 0x20c520930108d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2945 : Cert 2945 3 0xb5160472c6351 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2948 : Cert 2948 3 0x42111074420d1 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2951 : Cert 2951 3 0xd3d508d4473d4 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2954 : Cert 2954 3 0xb3d418a305189 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2957 : Cert 2957 3 0x729214d5c3393 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2960 : Cert 2960 3 0x320b09e8020cc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2963 : Cert 2963 3 0xf5990ce3c5395 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2966 : Cert 2966 3 0x46dd10d3c224a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2969 : Cert 2969 3 0x235210b404251 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2972 : Cert 2972 3 0x10cb10a481519 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2975 : Cert 2975 3 0x724f0ca54b350 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2978 : Cert 2978 3 0x234e18b3051cf :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2981 : Cert 2981 3 0xc35320938108d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2984 : Cert 2984 3 0x418720c486251 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2987 : Cert 2987 3 0x72520c83c20c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2990 : Cert 2990 3 0x10d708354959a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2993 : Cert 2993 3 0x41893d358830d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2996 : Cert 2996 3 0x82cd146311517 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c2999 : Cert 2999 3 0x624a24c3c22d4 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3002 : Cert 3002 3 0x314b14b30a556 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3005 : Cert 3005 3 0x418f1893c530e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3008 : Cert 3008 3 0xa31924c34134f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3011 : Cert 3011 3 0x2197292546216 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3014 : Cert 3014 3 0x96661462053d1 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3017 : Cert 3017 3 0x11902092c6354 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3020 : Cert 3020 3 0x130e04a589494 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3023 : Cert 3023 3 0x149d083802146 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3026 : Cert 3026 3 0x524d11044d493 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3029 : Cert 3029 3 0x421210930418b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3032 : Cert 3032 3 0x434f0c73c43d1 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3035 : Cert 3035 3 0x318724d402515 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3038 : Cert 3038 3 0x355b0852c5458 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3041 : Cert 3041 3 0xf41210748c494 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3044 : Cert 3044 3 0x825d2ce4453d1 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3047 : Cert 3047 3 0x210e0834843d3 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3050 : Cert 3050 3 0x20cb4114c1096 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3053 : Cert 3053 3 0x11cd0c454f516 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3056 : Cert 3056 3 0x41990c8383105 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3059 : Cert 3059 3 0x13d60ca3c128f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3062 : Cert 3062 3 0x92d9151509398 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3065 : Cert 3065 3 0xd4121c82c220b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3068 : Cert 3068 3 0x83544da8861d0 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3071 : Cert 3071 3 0x13d714a2c72cc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3074 : Cert 3074 3 0x11ca28e403251 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3077 : Cert 3077 3 0xf45349454828c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3080 : Cert 3080 3 0x11891055104d5 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3083 : Cert 3083 3 0xc399046292517 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3086 : Cert 3086 3 0xb3540514c134e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3089 : Cert 3089 3 0x51cc1cd88128c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3092 : Cert 3092 3 0x739420b388356 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3095 : Cert 3095 3 0x314739d8461c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3098 : Cert 3098 3 0x120e2cd38b452 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3101 : Cert 3101 3 0x11ca0894831ca :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3104 : Cert 3104 3 0x10861114c5257 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3107 : Cert 3107 3 0x1351a04d3cb30e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3110 : Cert 3110 3 0x13d1083201108 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3113 : Cert 3113 3 0x1049910f4ca313 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3116 : Cert 3116 3 0xd4551084c518a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3119 : Cert 3119 3 0x11482d148108a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3122 : Cert 3122 3 0x361910a3c61d6 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3125 : Cert 3125 3 0x61c9148252558 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3128 : Cert 3128 3 0x518b1cd4cb4de :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3131 : Cert 3131 3 0x310630f507216 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3134 : Cert 3134 3 0xa30f412584149 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3137 : Cert 3137 3 0xa2ce3537451d6 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3140 : Cert 3140 3 0x20d03125c53d0 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3143 : Cert 3143 3 0x124f2155c828c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3146 : Cert 3146 3 0x430f1ca4462d2 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3149 : Cert 3149 3 0x31500914820d6 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3152 : Cert 3152 3 0x64531515c6455 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3155 : Cert 3155 3 0xa3980484c230f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3158 : Cert 3158 3 0x2187452505253 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3161 : Cert 3161 3 0xa3523d04d0458 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3164 : Cert 3164 3 0x129228d4462cc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3167 : Cert 3167 3 0x110949f84345f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3170 : Cert 3170 3 0x314734e4c2256 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3173 : Cert 3173 3 0x11061c928e454 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3176 : Cert 3176 3 0xb41414848528d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3179 : Cert 3179 3 0x328c042382316 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3182 : Cert 3182 3 0x228b0c82c230d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3185 : Cert 3185 3 0x22090c63c12cf :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3188 : Cert 3188 3 0x110c3124c420f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3191 : Cert 3191 3 0x720c1c8641106 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3194 : Cert 3194 3 0x51dd04e4c838f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3197 : Cert 3197 3 0x725210934e416 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3200 : Cert 3200 3 0x33182092c418b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3203 : Cert 3203 3 0x22510473031ce :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3206 : Cert 3206 3 0x33500c61c620f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3209 : Cert 3209 3 0x528c2ce6c5315 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3212 : Cert 3212 3 0x118e05078528d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3215 : Cert 3215 3 0x72550cb54720f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3218 : Cert 3218 3 0x520f0ca60824a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3221 : Cert 3221 3 0x1049314d38518b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3224 : Cert 3224 3 0x51c90c43014d7 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3227 : Cert 3227 3 0x724c1092861c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3230 : Cert 3230 3 0x724c2093c828f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3233 : Cert 3233 3 0x82d519e7c6216 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3236 : Cert 3236 3 0xe3d31084c4191 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3239 : Cert 3239 3 0x214c08330218e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3242 : Cert 3242 3 0x31cc14d58735b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3245 : Cert 3245 3 0x210e04430428b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3248 : Cert 3248 3 0x82cf20c38120f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3251 : Cert 3251 3 0x314a18c3c5189 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3254 : Cert 3254 3 0x269f1074432d3 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3257 : Cert 3257 3 0x111608b403290 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3260 : Cert 3260 3 0x734f28c4851ca :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3263 : Cert 3263 3 0x74120854433d1 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3266 : Cert 3266 3 0x928b293501093 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3269 : Cert 3269 3 0x10cb0472820d6 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3272 : Cert 3272 3 0xb41818b301297 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3275 : Cert 3275 3 0x15990842ca358 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3278 : Cert 3278 3 0x63d0083381316 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3281 : Cert 3281 3 0x1571e24c3c83d1 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3284 : Cert 3284 3 0x94d404448d458 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3287 : Cert 3287 3 0x72512d254f453 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3290 : Cert 3290 3 0x418f0474831cb :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3293 : Cert 3293 3 0xc4d41c838f494 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3296 : Cert 3296 3 0x415530f5cd393 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3299 : Cert 3299 3 0x429808720e452 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3302 : Cert 3302 3 0x345320b50520b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3305 : Cert 3305 3 0x228f1d05c824c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3308 : Cert 3308 3 0x13d81945c530e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3311 : Cert 3311 3 0xf4d60c93861ce :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3314 : Cert 3314 3 0x41d308830534f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3317 : Cert 3317 3 0x120e086447456 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3320 : Cert 3320 3 0x720c1c9284291 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3323 : Cert 3323 3 0xa4d90c524a39c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3326 : Cert 3326 3 0x22511d66033db :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3329 : Cert 3329 3 0xb4521cc404518 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3332 : Cert 3332 3 0x11061c840b398 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3335 : Cert 3335 3 0x108c14a2c22d4 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3338 : Cert 3338 3 0x51cb3105823d1 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3341 : Cert 3341 3 0xf59914624c4d9 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3344 : Cert 3344 3 0x118f04424f6de :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3347 : Cert 3347 3 0x114d418c3d0497 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3350 : Cert 3350 3 0x135151cd40d396 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3353 : Cert 3353 3 0x418a0c928120a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3356 : Cert 3356 3 0x62133d16063d5 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3359 : Cert 3359 3 0x428c14f487257 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3362 : Cert 3362 3 0x41cf08a3841cb :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3365 : Cert 3365 3 0x641204b3823d8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3368 : Cert 3368 3 0x128f0c6201147 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3371 : Cert 3371 3 0x418e1c841275e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3374 : Cert 3374 3 0x124b1093414d8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3377 : Cert 3377 3 0x95191ca2c42d9 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3380 : Cert 3380 3 0x23540441c72cc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3383 : Cert 3383 3 0xc4130c954114c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3386 : Cert 3386 3 0xc391419682253 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3389 : Cert 3389 3 0x11cf2917443d1 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3392 : Cert 3392 3 0x330d08c386357 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3395 : Cert 3395 3 0x1113046346296 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3398 : Cert 3398 3 0x634e10850218b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3401 : Cert 3401 3 0x630f18844230f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3404 : Cert 3404 3 0xc356089603152 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3407 : Cert 3407 3 0x634e18f4052d1 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3410 : Cert 3410 3 0x414f148383215 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3413 : Cert 3413 3 0x62911d04c624e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3416 : Cert 3416 3 0x528f0831416dc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3419 : Cert 3419 3 0x539304318324c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3422 : Cert 3422 3 0x63d61493c6311 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3425 : Cert 3425 3 0x1310250484251 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3428 : Cert 3428 3 0x318d18c40d411 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3431 : Cert 3431 3 0xc65c04264c455 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3434 : Cert 3434 3 0x24d414e3cc34e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3437 : Cert 3437 3 0x10cd0c518a412 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3440 : Cert 3440 3 0x31c81093c141b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3443 : Cert 3443 3 0x21550c73434da :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3446 : Cert 3446 3 0x62d11cd408455 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3449 : Cert 3449 3 0x93930c82c82d5 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3452 : Cert 3452 3 0x155d904640110e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3455 : Cert 3455 3 0x61c92524c1253 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3458 : Cert 3458 3 0xd5983124ce3d4 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3461 : Cert 3461 3 0x10cf14c487294 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3464 : Cert 3464 3 0xc41304654318b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3467 : Cert 3467 3 0x642604a34669c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3470 : Cert 3470 3 0x739120b54624b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3473 : Cert 3473 3 0xd41e0cc6021ca :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3476 : Cert 3476 3 0x931630f40441d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3479 : Cert 3479 3 0x629034f4c7515 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3482 : Cert 3482 3 0x20cd08530414f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3485 : Cert 3485 3 0x32d408b5c41c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3488 : Cert 3488 3 0x33101474c12cc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3491 : Cert 3491 3 0x1493146307393 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3494 : Cert 3494 3 0x45630c72494d9 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3497 : Cert 3497 3 0x461d04d5c314c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3500 : Cert 3500 3 0x634f0883c61c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3503 : Cert 3503 3 0x22a02915c4146 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3506 : Cert 3506 3 0x61ca18e54314d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3509 : Cert 3509 3 0x328b0421c7317 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3512 : Cert 3512 3 0x424b08a4068e5 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3515 : Cert 3515 3 0xc39608b3c9291 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3518 : Cert 3518 3 0x3760209309390 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3521 : Cert 3521 3 0x23172ce549392 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3524 : Cert 3524 3 0xa2cc147284393 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3527 : Cert 3527 3 0x21d51d264328d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3530 : Cert 3530 3 0x31c904348524a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3533 : Cert 3533 3 0x229420e4420de :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3536 : Cert 3536 3 0x518d10a5851cc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3539 : Cert 3539 3 0x21d704a341090 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3542 : Cert 3542 3 0x2395084205413 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3545 : Cert 3545 3 0xc5da08b404149 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3548 : Cert 3548 3 0x130d0c638530e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3551 : Cert 3551 3 0x20cd1893c31cd :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3554 : Cert 3554 3 0x310b3d97115d8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3557 : Cert 3557 3 0x20d61886c520e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3560 : Cert 3560 3 0x31c80493c20d1 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3563 : Cert 3563 3 0xc4560432863d2 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3566 : Cert 3566 3 0xa315314601188 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3569 : Cert 3569 3 0x335e04734124d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3572 : Cert 3572 3 0xb4d708834720f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3575 : Cert 3575 3 0x118d0ca4c2257 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3578 : Cert 3578 3 0x73d318e505251 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3581 : Cert 3581 3 0x228e14c3823d6 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3584 : Cert 3584 3 0x839320a50a319 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3587 : Cert 3587 3 0x871e1d048519a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3590 : Cert 3590 3 0xe86610534218b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3593 : Cert 3593 3 0x239c0453851cd :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3596 : Cert 3596 3 0x11580c9585194 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3599 : Cert 3599 2 0x8524534f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem intervalRows : ∀ n : ℕ, 20 ≤ n → n < 3601 →
    rowGoal n (packedRow n) :=
  (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c20) (certified c23)) (joinIntervals (certified c26) (certified c29))) (joinIntervals (joinIntervals (certified c32) (certified c35)) (joinIntervals (certified c38) (joinIntervals (certified c41) (certified c44))))) (joinIntervals (joinIntervals (joinIntervals (certified c47) (certified c50)) (joinIntervals (certified c53) (certified c56))) (joinIntervals (joinIntervals (certified c59) (certified c62)) (joinIntervals (certified c65) (joinIntervals (certified c68) (certified c71)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c74) (certified c77)) (joinIntervals (certified c80) (certified c83))) (joinIntervals (joinIntervals (certified c86) (certified c89)) (joinIntervals (certified c92) (joinIntervals (certified c95) (certified c98))))) (joinIntervals (joinIntervals (joinIntervals (certified c101) (certified c104)) (joinIntervals (certified c107) (joinIntervals (certified c110) (certified c113)))) (joinIntervals (joinIntervals (certified c116) (certified c119)) (joinIntervals (certified c122) (joinIntervals (certified c125) (certified c128))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c131) (certified c134)) (joinIntervals (certified c137) (certified c140))) (joinIntervals (joinIntervals (certified c143) (certified c146)) (joinIntervals (certified c149) (joinIntervals (certified c152) (certified c155))))) (joinIntervals (joinIntervals (joinIntervals (certified c158) (certified c161)) (joinIntervals (certified c164) (certified c167))) (joinIntervals (joinIntervals (certified c170) (certified c173)) (joinIntervals (certified c176) (joinIntervals (certified c179) (certified c182)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c185) (certified c188)) (joinIntervals (certified c191) (certified c194))) (joinIntervals (joinIntervals (certified c197) (certified c200)) (joinIntervals (certified c203) (joinIntervals (certified c206) (certified c209))))) (joinIntervals (joinIntervals (joinIntervals (certified c212) (certified c215)) (joinIntervals (certified c218) (joinIntervals (certified c221) (certified c224)))) (joinIntervals (joinIntervals (certified c227) (certified c230)) (joinIntervals (certified c233) (joinIntervals (certified c236) (certified c239)))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c242) (certified c245)) (joinIntervals (certified c248) (certified c251))) (joinIntervals (joinIntervals (certified c254) (certified c257)) (joinIntervals (certified c260) (joinIntervals (certified c263) (certified c266))))) (joinIntervals (joinIntervals (joinIntervals (certified c269) (certified c272)) (joinIntervals (certified c275) (certified c278))) (joinIntervals (joinIntervals (certified c281) (certified c284)) (joinIntervals (certified c287) (joinIntervals (certified c290) (certified c293)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c296) (certified c299)) (joinIntervals (certified c302) (certified c305))) (joinIntervals (joinIntervals (certified c308) (certified c311)) (joinIntervals (certified c314) (joinIntervals (certified c317) (certified c320))))) (joinIntervals (joinIntervals (joinIntervals (certified c323) (certified c326)) (joinIntervals (certified c329) (joinIntervals (certified c332) (certified c335)))) (joinIntervals (joinIntervals (certified c338) (certified c341)) (joinIntervals (certified c344) (joinIntervals (certified c347) (certified c350))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c353) (certified c356)) (joinIntervals (certified c359) (certified c362))) (joinIntervals (joinIntervals (certified c365) (certified c368)) (joinIntervals (certified c371) (joinIntervals (certified c374) (certified c377))))) (joinIntervals (joinIntervals (joinIntervals (certified c380) (certified c383)) (joinIntervals (certified c386) (joinIntervals (certified c389) (certified c392)))) (joinIntervals (joinIntervals (certified c395) (certified c398)) (joinIntervals (certified c401) (joinIntervals (certified c404) (certified c407)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c410) (certified c413)) (joinIntervals (certified c416) (certified c419))) (joinIntervals (joinIntervals (certified c422) (certified c425)) (joinIntervals (certified c428) (joinIntervals (certified c431) (certified c434))))) (joinIntervals (joinIntervals (joinIntervals (certified c437) (certified c440)) (joinIntervals (certified c443) (joinIntervals (certified c446) (certified c449)))) (joinIntervals (joinIntervals (certified c452) (certified c455)) (joinIntervals (certified c458) (joinIntervals (certified c461) (certified c464))))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c467) (certified c470)) (joinIntervals (certified c473) (certified c476))) (joinIntervals (joinIntervals (certified c479) (certified c482)) (joinIntervals (certified c485) (joinIntervals (certified c488) (certified c491))))) (joinIntervals (joinIntervals (joinIntervals (certified c494) (certified c497)) (joinIntervals (certified c500) (certified c503))) (joinIntervals (joinIntervals (certified c506) (certified c509)) (joinIntervals (certified c512) (joinIntervals (certified c515) (certified c518)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c521) (certified c524)) (joinIntervals (certified c527) (certified c530))) (joinIntervals (joinIntervals (certified c533) (certified c536)) (joinIntervals (certified c539) (joinIntervals (certified c542) (certified c545))))) (joinIntervals (joinIntervals (joinIntervals (certified c548) (certified c551)) (joinIntervals (certified c554) (joinIntervals (certified c557) (certified c560)))) (joinIntervals (joinIntervals (certified c563) (certified c566)) (joinIntervals (certified c569) (joinIntervals (certified c572) (certified c575))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c578) (certified c581)) (joinIntervals (certified c584) (certified c587))) (joinIntervals (joinIntervals (certified c590) (certified c593)) (joinIntervals (certified c596) (joinIntervals (certified c599) (certified c602))))) (joinIntervals (joinIntervals (joinIntervals (certified c605) (certified c608)) (joinIntervals (certified c611) (certified c614))) (joinIntervals (joinIntervals (certified c617) (certified c620)) (joinIntervals (certified c623) (joinIntervals (certified c626) (certified c629)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c632) (certified c635)) (joinIntervals (certified c638) (certified c641))) (joinIntervals (joinIntervals (certified c644) (certified c647)) (joinIntervals (certified c650) (joinIntervals (certified c653) (certified c656))))) (joinIntervals (joinIntervals (joinIntervals (certified c659) (certified c662)) (joinIntervals (certified c665) (joinIntervals (certified c668) (certified c671)))) (joinIntervals (joinIntervals (certified c674) (certified c677)) (joinIntervals (certified c680) (joinIntervals (certified c683) (certified c686)))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c689) (certified c692)) (joinIntervals (certified c695) (certified c698))) (joinIntervals (joinIntervals (certified c701) (certified c704)) (joinIntervals (certified c707) (joinIntervals (certified c710) (certified c713))))) (joinIntervals (joinIntervals (joinIntervals (certified c716) (certified c719)) (joinIntervals (certified c722) (certified c725))) (joinIntervals (joinIntervals (certified c728) (certified c731)) (joinIntervals (certified c734) (joinIntervals (certified c737) (certified c740)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c743) (certified c746)) (joinIntervals (certified c749) (certified c752))) (joinIntervals (joinIntervals (certified c755) (certified c758)) (joinIntervals (certified c761) (joinIntervals (certified c764) (certified c767))))) (joinIntervals (joinIntervals (joinIntervals (certified c770) (certified c773)) (joinIntervals (certified c776) (joinIntervals (certified c779) (certified c782)))) (joinIntervals (joinIntervals (certified c785) (certified c788)) (joinIntervals (certified c791) (joinIntervals (certified c794) (certified c797))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c800) (certified c803)) (joinIntervals (certified c806) (certified c809))) (joinIntervals (joinIntervals (certified c812) (certified c815)) (joinIntervals (certified c818) (joinIntervals (certified c821) (certified c824))))) (joinIntervals (joinIntervals (joinIntervals (certified c827) (certified c830)) (joinIntervals (certified c833) (joinIntervals (certified c836) (certified c839)))) (joinIntervals (joinIntervals (certified c842) (certified c845)) (joinIntervals (certified c848) (joinIntervals (certified c851) (certified c854)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c857) (certified c860)) (joinIntervals (certified c863) (certified c866))) (joinIntervals (joinIntervals (certified c869) (certified c872)) (joinIntervals (certified c875) (joinIntervals (certified c878) (certified c881))))) (joinIntervals (joinIntervals (joinIntervals (certified c884) (certified c887)) (joinIntervals (certified c890) (joinIntervals (certified c893) (certified c896)))) (joinIntervals (joinIntervals (certified c899) (certified c902)) (joinIntervals (certified c905) (joinIntervals (certified c908) (certified c911)))))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c914) (certified c917)) (joinIntervals (certified c920) (certified c923))) (joinIntervals (joinIntervals (certified c926) (certified c929)) (joinIntervals (certified c932) (joinIntervals (certified c935) (certified c938))))) (joinIntervals (joinIntervals (joinIntervals (certified c941) (certified c944)) (joinIntervals (certified c947) (certified c950))) (joinIntervals (joinIntervals (certified c953) (certified c956)) (joinIntervals (certified c959) (joinIntervals (certified c962) (certified c965)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c968) (certified c971)) (joinIntervals (certified c974) (certified c977))) (joinIntervals (joinIntervals (certified c980) (certified c983)) (joinIntervals (certified c986) (joinIntervals (certified c989) (certified c992))))) (joinIntervals (joinIntervals (joinIntervals (certified c995) (certified c998)) (joinIntervals (certified c1001) (joinIntervals (certified c1004) (certified c1007)))) (joinIntervals (joinIntervals (certified c1010) (certified c1013)) (joinIntervals (certified c1016) (joinIntervals (certified c1019) (certified c1022))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c1025) (certified c1028)) (joinIntervals (certified c1031) (certified c1034))) (joinIntervals (joinIntervals (certified c1037) (certified c1040)) (joinIntervals (certified c1043) (joinIntervals (certified c1046) (certified c1049))))) (joinIntervals (joinIntervals (joinIntervals (certified c1052) (certified c1055)) (joinIntervals (certified c1058) (certified c1061))) (joinIntervals (joinIntervals (certified c1064) (certified c1067)) (joinIntervals (certified c1070) (joinIntervals (certified c1073) (certified c1076)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c1079) (certified c1082)) (joinIntervals (certified c1085) (certified c1088))) (joinIntervals (joinIntervals (certified c1091) (certified c1094)) (joinIntervals (certified c1097) (joinIntervals (certified c1100) (certified c1103))))) (joinIntervals (joinIntervals (joinIntervals (certified c1106) (certified c1109)) (joinIntervals (certified c1112) (joinIntervals (certified c1115) (certified c1118)))) (joinIntervals (joinIntervals (certified c1121) (certified c1124)) (joinIntervals (certified c1127) (joinIntervals (certified c1130) (certified c1133)))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c1136) (certified c1139)) (joinIntervals (certified c1142) (certified c1145))) (joinIntervals (joinIntervals (certified c1148) (certified c1151)) (joinIntervals (certified c1154) (joinIntervals (certified c1157) (certified c1160))))) (joinIntervals (joinIntervals (joinIntervals (certified c1163) (certified c1166)) (joinIntervals (certified c1169) (certified c1172))) (joinIntervals (joinIntervals (certified c1175) (certified c1178)) (joinIntervals (certified c1181) (joinIntervals (certified c1184) (certified c1187)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c1190) (certified c1193)) (joinIntervals (certified c1196) (certified c1199))) (joinIntervals (joinIntervals (certified c1202) (certified c1205)) (joinIntervals (certified c1208) (joinIntervals (certified c1211) (certified c1214))))) (joinIntervals (joinIntervals (joinIntervals (certified c1217) (certified c1220)) (joinIntervals (certified c1223) (joinIntervals (certified c1226) (certified c1229)))) (joinIntervals (joinIntervals (certified c1232) (certified c1235)) (joinIntervals (certified c1238) (joinIntervals (certified c1241) (certified c1244))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c1247) (certified c1250)) (joinIntervals (certified c1253) (certified c1256))) (joinIntervals (joinIntervals (certified c1259) (certified c1262)) (joinIntervals (certified c1265) (joinIntervals (certified c1268) (certified c1271))))) (joinIntervals (joinIntervals (joinIntervals (certified c1274) (certified c1277)) (joinIntervals (certified c1280) (joinIntervals (certified c1283) (certified c1286)))) (joinIntervals (joinIntervals (certified c1289) (certified c1292)) (joinIntervals (certified c1295) (joinIntervals (certified c1298) (certified c1301)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c1304) (certified c1307)) (joinIntervals (certified c1310) (certified c1313))) (joinIntervals (joinIntervals (certified c1316) (certified c1319)) (joinIntervals (certified c1322) (joinIntervals (certified c1325) (certified c1328))))) (joinIntervals (joinIntervals (joinIntervals (certified c1331) (certified c1334)) (joinIntervals (certified c1337) (joinIntervals (certified c1340) (certified c1343)))) (joinIntervals (joinIntervals (certified c1346) (certified c1349)) (joinIntervals (certified c1352) (joinIntervals (certified c1355) (certified c1358))))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c1361) (certified c1364)) (joinIntervals (certified c1367) (certified c1370))) (joinIntervals (joinIntervals (certified c1373) (certified c1376)) (joinIntervals (certified c1379) (joinIntervals (certified c1382) (certified c1385))))) (joinIntervals (joinIntervals (joinIntervals (certified c1388) (certified c1391)) (joinIntervals (certified c1394) (certified c1397))) (joinIntervals (joinIntervals (certified c1400) (certified c1403)) (joinIntervals (certified c1406) (joinIntervals (certified c1409) (certified c1412)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c1415) (certified c1418)) (joinIntervals (certified c1421) (certified c1424))) (joinIntervals (joinIntervals (certified c1427) (certified c1430)) (joinIntervals (certified c1433) (joinIntervals (certified c1436) (certified c1439))))) (joinIntervals (joinIntervals (joinIntervals (certified c1442) (certified c1445)) (joinIntervals (certified c1448) (joinIntervals (certified c1451) (certified c1454)))) (joinIntervals (joinIntervals (certified c1457) (certified c1460)) (joinIntervals (certified c1463) (joinIntervals (certified c1466) (certified c1469))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c1472) (certified c1475)) (joinIntervals (certified c1478) (certified c1481))) (joinIntervals (joinIntervals (certified c1484) (certified c1487)) (joinIntervals (certified c1490) (joinIntervals (certified c1493) (certified c1496))))) (joinIntervals (joinIntervals (joinIntervals (certified c1499) (certified c1502)) (joinIntervals (certified c1505) (joinIntervals (certified c1508) (certified c1511)))) (joinIntervals (joinIntervals (certified c1514) (certified c1517)) (joinIntervals (certified c1520) (joinIntervals (certified c1523) (certified c1526)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c1529) (certified c1532)) (joinIntervals (certified c1535) (certified c1538))) (joinIntervals (joinIntervals (certified c1541) (certified c1544)) (joinIntervals (certified c1547) (joinIntervals (certified c1550) (certified c1553))))) (joinIntervals (joinIntervals (joinIntervals (certified c1556) (certified c1559)) (joinIntervals (certified c1562) (joinIntervals (certified c1565) (certified c1568)))) (joinIntervals (joinIntervals (certified c1571) (certified c1574)) (joinIntervals (certified c1577) (joinIntervals (certified c1580) (certified c1583)))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c1586) (certified c1589)) (joinIntervals (certified c1592) (certified c1595))) (joinIntervals (joinIntervals (certified c1598) (certified c1601)) (joinIntervals (certified c1604) (joinIntervals (certified c1607) (certified c1610))))) (joinIntervals (joinIntervals (joinIntervals (certified c1613) (certified c1616)) (joinIntervals (certified c1619) (certified c1622))) (joinIntervals (joinIntervals (certified c1625) (certified c1628)) (joinIntervals (certified c1631) (joinIntervals (certified c1634) (certified c1637)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c1640) (certified c1643)) (joinIntervals (certified c1646) (certified c1649))) (joinIntervals (joinIntervals (certified c1652) (certified c1655)) (joinIntervals (certified c1658) (joinIntervals (certified c1661) (certified c1664))))) (joinIntervals (joinIntervals (joinIntervals (certified c1667) (certified c1670)) (joinIntervals (certified c1673) (joinIntervals (certified c1676) (certified c1679)))) (joinIntervals (joinIntervals (certified c1682) (certified c1685)) (joinIntervals (certified c1688) (joinIntervals (certified c1691) (certified c1694))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c1697) (certified c1700)) (joinIntervals (certified c1703) (certified c1706))) (joinIntervals (joinIntervals (certified c1709) (certified c1712)) (joinIntervals (certified c1715) (joinIntervals (certified c1718) (certified c1721))))) (joinIntervals (joinIntervals (joinIntervals (certified c1724) (certified c1727)) (joinIntervals (certified c1730) (joinIntervals (certified c1733) (certified c1736)))) (joinIntervals (joinIntervals (certified c1739) (certified c1742)) (joinIntervals (certified c1745) (joinIntervals (certified c1748) (certified c1751)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c1754) (certified c1757)) (joinIntervals (certified c1760) (certified c1763))) (joinIntervals (joinIntervals (certified c1766) (certified c1769)) (joinIntervals (certified c1772) (joinIntervals (certified c1775) (certified c1778))))) (joinIntervals (joinIntervals (joinIntervals (certified c1781) (certified c1784)) (joinIntervals (certified c1787) (joinIntervals (certified c1790) (certified c1793)))) (joinIntervals (joinIntervals (certified c1796) (certified c1799)) (joinIntervals (certified c1802) (joinIntervals (certified c1805) (certified c1808))))))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c1811) (certified c1814)) (joinIntervals (certified c1817) (certified c1820))) (joinIntervals (joinIntervals (certified c1823) (certified c1826)) (joinIntervals (certified c1829) (joinIntervals (certified c1832) (certified c1835))))) (joinIntervals (joinIntervals (joinIntervals (certified c1838) (certified c1841)) (joinIntervals (certified c1844) (certified c1847))) (joinIntervals (joinIntervals (certified c1850) (certified c1853)) (joinIntervals (certified c1856) (joinIntervals (certified c1859) (certified c1862)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c1865) (certified c1868)) (joinIntervals (certified c1871) (certified c1874))) (joinIntervals (joinIntervals (certified c1877) (certified c1880)) (joinIntervals (certified c1883) (joinIntervals (certified c1886) (certified c1889))))) (joinIntervals (joinIntervals (joinIntervals (certified c1892) (certified c1895)) (joinIntervals (certified c1898) (joinIntervals (certified c1901) (certified c1904)))) (joinIntervals (joinIntervals (certified c1907) (certified c1910)) (joinIntervals (certified c1913) (joinIntervals (certified c1916) (certified c1919))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c1922) (certified c1925)) (joinIntervals (certified c1928) (certified c1931))) (joinIntervals (joinIntervals (certified c1934) (certified c1937)) (joinIntervals (certified c1940) (joinIntervals (certified c1943) (certified c1946))))) (joinIntervals (joinIntervals (joinIntervals (certified c1949) (certified c1952)) (joinIntervals (certified c1955) (certified c1958))) (joinIntervals (joinIntervals (certified c1961) (certified c1964)) (joinIntervals (certified c1967) (joinIntervals (certified c1970) (certified c1973)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c1976) (certified c1979)) (joinIntervals (certified c1982) (certified c1985))) (joinIntervals (joinIntervals (certified c1988) (certified c1991)) (joinIntervals (certified c1994) (joinIntervals (certified c1997) (certified c2000))))) (joinIntervals (joinIntervals (joinIntervals (certified c2003) (certified c2006)) (joinIntervals (certified c2009) (joinIntervals (certified c2012) (certified c2015)))) (joinIntervals (joinIntervals (certified c2018) (certified c2021)) (joinIntervals (certified c2024) (joinIntervals (certified c2027) (certified c2030)))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c2033) (certified c2036)) (joinIntervals (certified c2039) (certified c2042))) (joinIntervals (joinIntervals (certified c2045) (certified c2048)) (joinIntervals (certified c2051) (joinIntervals (certified c2054) (certified c2057))))) (joinIntervals (joinIntervals (joinIntervals (certified c2060) (certified c2063)) (joinIntervals (certified c2066) (certified c2069))) (joinIntervals (joinIntervals (certified c2072) (certified c2075)) (joinIntervals (certified c2078) (joinIntervals (certified c2081) (certified c2084)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c2087) (certified c2090)) (joinIntervals (certified c2093) (certified c2096))) (joinIntervals (joinIntervals (certified c2099) (certified c2102)) (joinIntervals (certified c2105) (joinIntervals (certified c2108) (certified c2111))))) (joinIntervals (joinIntervals (joinIntervals (certified c2114) (certified c2117)) (joinIntervals (certified c2120) (joinIntervals (certified c2123) (certified c2126)))) (joinIntervals (joinIntervals (certified c2129) (certified c2132)) (joinIntervals (certified c2135) (joinIntervals (certified c2138) (certified c2141))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c2144) (certified c2147)) (joinIntervals (certified c2150) (certified c2153))) (joinIntervals (joinIntervals (certified c2156) (certified c2159)) (joinIntervals (certified c2162) (joinIntervals (certified c2165) (certified c2168))))) (joinIntervals (joinIntervals (joinIntervals (certified c2171) (certified c2174)) (joinIntervals (certified c2177) (joinIntervals (certified c2180) (certified c2183)))) (joinIntervals (joinIntervals (certified c2186) (certified c2189)) (joinIntervals (certified c2192) (joinIntervals (certified c2195) (certified c2198)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c2201) (certified c2204)) (joinIntervals (certified c2207) (certified c2210))) (joinIntervals (joinIntervals (certified c2213) (certified c2216)) (joinIntervals (certified c2219) (joinIntervals (certified c2222) (certified c2225))))) (joinIntervals (joinIntervals (joinIntervals (certified c2228) (certified c2231)) (joinIntervals (certified c2234) (joinIntervals (certified c2237) (certified c2240)))) (joinIntervals (joinIntervals (certified c2243) (certified c2246)) (joinIntervals (certified c2249) (joinIntervals (certified c2252) (certified c2255))))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c2258) (certified c2261)) (joinIntervals (certified c2264) (certified c2267))) (joinIntervals (joinIntervals (certified c2270) (certified c2273)) (joinIntervals (certified c2276) (joinIntervals (certified c2279) (certified c2282))))) (joinIntervals (joinIntervals (joinIntervals (certified c2285) (certified c2288)) (joinIntervals (certified c2291) (certified c2294))) (joinIntervals (joinIntervals (certified c2297) (certified c2300)) (joinIntervals (certified c2303) (joinIntervals (certified c2306) (certified c2309)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c2312) (certified c2315)) (joinIntervals (certified c2318) (certified c2321))) (joinIntervals (joinIntervals (certified c2324) (certified c2327)) (joinIntervals (certified c2330) (joinIntervals (certified c2333) (certified c2336))))) (joinIntervals (joinIntervals (joinIntervals (certified c2339) (certified c2342)) (joinIntervals (certified c2345) (joinIntervals (certified c2348) (certified c2351)))) (joinIntervals (joinIntervals (certified c2354) (certified c2357)) (joinIntervals (certified c2360) (joinIntervals (certified c2363) (certified c2366))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c2369) (certified c2372)) (joinIntervals (certified c2375) (certified c2378))) (joinIntervals (joinIntervals (certified c2381) (certified c2384)) (joinIntervals (certified c2387) (joinIntervals (certified c2390) (certified c2393))))) (joinIntervals (joinIntervals (joinIntervals (certified c2396) (certified c2399)) (joinIntervals (certified c2402) (certified c2405))) (joinIntervals (joinIntervals (certified c2408) (certified c2411)) (joinIntervals (certified c2414) (joinIntervals (certified c2417) (certified c2420)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c2423) (certified c2426)) (joinIntervals (certified c2429) (certified c2432))) (joinIntervals (joinIntervals (certified c2435) (certified c2438)) (joinIntervals (certified c2441) (joinIntervals (certified c2444) (certified c2447))))) (joinIntervals (joinIntervals (joinIntervals (certified c2450) (certified c2453)) (joinIntervals (certified c2456) (joinIntervals (certified c2459) (certified c2462)))) (joinIntervals (joinIntervals (certified c2465) (certified c2468)) (joinIntervals (certified c2471) (joinIntervals (certified c2474) (certified c2477)))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c2480) (certified c2483)) (joinIntervals (certified c2486) (certified c2489))) (joinIntervals (joinIntervals (certified c2492) (certified c2495)) (joinIntervals (certified c2498) (joinIntervals (certified c2501) (certified c2504))))) (joinIntervals (joinIntervals (joinIntervals (certified c2507) (certified c2510)) (joinIntervals (certified c2513) (certified c2516))) (joinIntervals (joinIntervals (certified c2519) (certified c2522)) (joinIntervals (certified c2525) (joinIntervals (certified c2528) (certified c2531)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c2534) (certified c2537)) (joinIntervals (certified c2540) (certified c2543))) (joinIntervals (joinIntervals (certified c2546) (certified c2549)) (joinIntervals (certified c2552) (joinIntervals (certified c2555) (certified c2558))))) (joinIntervals (joinIntervals (joinIntervals (certified c2561) (certified c2564)) (joinIntervals (certified c2567) (joinIntervals (certified c2570) (certified c2573)))) (joinIntervals (joinIntervals (certified c2576) (certified c2579)) (joinIntervals (certified c2582) (joinIntervals (certified c2585) (certified c2588))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c2591) (certified c2594)) (joinIntervals (certified c2597) (certified c2600))) (joinIntervals (joinIntervals (certified c2603) (certified c2606)) (joinIntervals (certified c2609) (joinIntervals (certified c2612) (certified c2615))))) (joinIntervals (joinIntervals (joinIntervals (certified c2618) (certified c2621)) (joinIntervals (certified c2624) (joinIntervals (certified c2627) (certified c2630)))) (joinIntervals (joinIntervals (certified c2633) (certified c2636)) (joinIntervals (certified c2639) (joinIntervals (certified c2642) (certified c2645)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c2648) (certified c2651)) (joinIntervals (certified c2654) (certified c2657))) (joinIntervals (joinIntervals (certified c2660) (certified c2663)) (joinIntervals (certified c2666) (joinIntervals (certified c2669) (certified c2672))))) (joinIntervals (joinIntervals (joinIntervals (certified c2675) (certified c2678)) (joinIntervals (certified c2681) (joinIntervals (certified c2684) (certified c2687)))) (joinIntervals (joinIntervals (certified c2690) (certified c2693)) (joinIntervals (certified c2696) (joinIntervals (certified c2699) (certified c2702)))))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c2705) (certified c2708)) (joinIntervals (certified c2711) (certified c2714))) (joinIntervals (joinIntervals (certified c2717) (certified c2720)) (joinIntervals (certified c2723) (joinIntervals (certified c2726) (certified c2729))))) (joinIntervals (joinIntervals (joinIntervals (certified c2732) (certified c2735)) (joinIntervals (certified c2738) (certified c2741))) (joinIntervals (joinIntervals (certified c2744) (certified c2747)) (joinIntervals (certified c2750) (joinIntervals (certified c2753) (certified c2756)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c2759) (certified c2762)) (joinIntervals (certified c2765) (certified c2768))) (joinIntervals (joinIntervals (certified c2771) (certified c2774)) (joinIntervals (certified c2777) (joinIntervals (certified c2780) (certified c2783))))) (joinIntervals (joinIntervals (joinIntervals (certified c2786) (certified c2789)) (joinIntervals (certified c2792) (joinIntervals (certified c2795) (certified c2798)))) (joinIntervals (joinIntervals (certified c2801) (certified c2804)) (joinIntervals (certified c2807) (joinIntervals (certified c2810) (certified c2813))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c2816) (certified c2819)) (joinIntervals (certified c2822) (certified c2825))) (joinIntervals (joinIntervals (certified c2828) (certified c2831)) (joinIntervals (certified c2834) (joinIntervals (certified c2837) (certified c2840))))) (joinIntervals (joinIntervals (joinIntervals (certified c2843) (certified c2846)) (joinIntervals (certified c2849) (certified c2852))) (joinIntervals (joinIntervals (certified c2855) (certified c2858)) (joinIntervals (certified c2861) (joinIntervals (certified c2864) (certified c2867)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c2870) (certified c2873)) (joinIntervals (certified c2876) (certified c2879))) (joinIntervals (joinIntervals (certified c2882) (certified c2885)) (joinIntervals (certified c2888) (joinIntervals (certified c2891) (certified c2894))))) (joinIntervals (joinIntervals (joinIntervals (certified c2897) (certified c2900)) (joinIntervals (certified c2903) (joinIntervals (certified c2906) (certified c2909)))) (joinIntervals (joinIntervals (certified c2912) (certified c2915)) (joinIntervals (certified c2918) (joinIntervals (certified c2921) (certified c2924)))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c2927) (certified c2930)) (joinIntervals (certified c2933) (certified c2936))) (joinIntervals (joinIntervals (certified c2939) (certified c2942)) (joinIntervals (certified c2945) (joinIntervals (certified c2948) (certified c2951))))) (joinIntervals (joinIntervals (joinIntervals (certified c2954) (certified c2957)) (joinIntervals (certified c2960) (certified c2963))) (joinIntervals (joinIntervals (certified c2966) (certified c2969)) (joinIntervals (certified c2972) (joinIntervals (certified c2975) (certified c2978)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c2981) (certified c2984)) (joinIntervals (certified c2987) (certified c2990))) (joinIntervals (joinIntervals (certified c2993) (certified c2996)) (joinIntervals (certified c2999) (joinIntervals (certified c3002) (certified c3005))))) (joinIntervals (joinIntervals (joinIntervals (certified c3008) (certified c3011)) (joinIntervals (certified c3014) (joinIntervals (certified c3017) (certified c3020)))) (joinIntervals (joinIntervals (certified c3023) (certified c3026)) (joinIntervals (certified c3029) (joinIntervals (certified c3032) (certified c3035))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c3038) (certified c3041)) (joinIntervals (certified c3044) (certified c3047))) (joinIntervals (joinIntervals (certified c3050) (certified c3053)) (joinIntervals (certified c3056) (joinIntervals (certified c3059) (certified c3062))))) (joinIntervals (joinIntervals (joinIntervals (certified c3065) (certified c3068)) (joinIntervals (certified c3071) (joinIntervals (certified c3074) (certified c3077)))) (joinIntervals (joinIntervals (certified c3080) (certified c3083)) (joinIntervals (certified c3086) (joinIntervals (certified c3089) (certified c3092)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c3095) (certified c3098)) (joinIntervals (certified c3101) (certified c3104))) (joinIntervals (joinIntervals (certified c3107) (certified c3110)) (joinIntervals (certified c3113) (joinIntervals (certified c3116) (certified c3119))))) (joinIntervals (joinIntervals (joinIntervals (certified c3122) (certified c3125)) (joinIntervals (certified c3128) (joinIntervals (certified c3131) (certified c3134)))) (joinIntervals (joinIntervals (certified c3137) (certified c3140)) (joinIntervals (certified c3143) (joinIntervals (certified c3146) (certified c3149))))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c3152) (certified c3155)) (joinIntervals (certified c3158) (certified c3161))) (joinIntervals (joinIntervals (certified c3164) (certified c3167)) (joinIntervals (certified c3170) (joinIntervals (certified c3173) (certified c3176))))) (joinIntervals (joinIntervals (joinIntervals (certified c3179) (certified c3182)) (joinIntervals (certified c3185) (certified c3188))) (joinIntervals (joinIntervals (certified c3191) (certified c3194)) (joinIntervals (certified c3197) (joinIntervals (certified c3200) (certified c3203)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c3206) (certified c3209)) (joinIntervals (certified c3212) (certified c3215))) (joinIntervals (joinIntervals (certified c3218) (certified c3221)) (joinIntervals (certified c3224) (joinIntervals (certified c3227) (certified c3230))))) (joinIntervals (joinIntervals (joinIntervals (certified c3233) (certified c3236)) (joinIntervals (certified c3239) (joinIntervals (certified c3242) (certified c3245)))) (joinIntervals (joinIntervals (certified c3248) (certified c3251)) (joinIntervals (certified c3254) (joinIntervals (certified c3257) (certified c3260))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c3263) (certified c3266)) (joinIntervals (certified c3269) (certified c3272))) (joinIntervals (joinIntervals (certified c3275) (certified c3278)) (joinIntervals (certified c3281) (joinIntervals (certified c3284) (certified c3287))))) (joinIntervals (joinIntervals (joinIntervals (certified c3290) (certified c3293)) (joinIntervals (certified c3296) (joinIntervals (certified c3299) (certified c3302)))) (joinIntervals (joinIntervals (certified c3305) (certified c3308)) (joinIntervals (certified c3311) (joinIntervals (certified c3314) (certified c3317)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c3320) (certified c3323)) (joinIntervals (certified c3326) (certified c3329))) (joinIntervals (joinIntervals (certified c3332) (certified c3335)) (joinIntervals (certified c3338) (joinIntervals (certified c3341) (certified c3344))))) (joinIntervals (joinIntervals (joinIntervals (certified c3347) (certified c3350)) (joinIntervals (certified c3353) (joinIntervals (certified c3356) (certified c3359)))) (joinIntervals (joinIntervals (certified c3362) (certified c3365)) (joinIntervals (certified c3368) (joinIntervals (certified c3371) (certified c3374)))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c3377) (certified c3380)) (joinIntervals (certified c3383) (certified c3386))) (joinIntervals (joinIntervals (certified c3389) (certified c3392)) (joinIntervals (certified c3395) (joinIntervals (certified c3398) (certified c3401))))) (joinIntervals (joinIntervals (joinIntervals (certified c3404) (certified c3407)) (joinIntervals (certified c3410) (certified c3413))) (joinIntervals (joinIntervals (certified c3416) (certified c3419)) (joinIntervals (certified c3422) (joinIntervals (certified c3425) (certified c3428)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c3431) (certified c3434)) (joinIntervals (certified c3437) (certified c3440))) (joinIntervals (joinIntervals (certified c3443) (certified c3446)) (joinIntervals (certified c3449) (joinIntervals (certified c3452) (certified c3455))))) (joinIntervals (joinIntervals (joinIntervals (certified c3458) (certified c3461)) (joinIntervals (certified c3464) (joinIntervals (certified c3467) (certified c3470)))) (joinIntervals (joinIntervals (certified c3473) (certified c3476)) (joinIntervals (certified c3479) (joinIntervals (certified c3482) (certified c3485))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c3488) (certified c3491)) (joinIntervals (certified c3494) (certified c3497))) (joinIntervals (joinIntervals (certified c3500) (certified c3503)) (joinIntervals (certified c3506) (joinIntervals (certified c3509) (certified c3512))))) (joinIntervals (joinIntervals (joinIntervals (certified c3515) (certified c3518)) (joinIntervals (certified c3521) (joinIntervals (certified c3524) (certified c3527)))) (joinIntervals (joinIntervals (certified c3530) (certified c3533)) (joinIntervals (certified c3536) (joinIntervals (certified c3539) (certified c3542)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c3545) (certified c3548)) (joinIntervals (certified c3551) (certified c3554))) (joinIntervals (joinIntervals (certified c3557) (certified c3560)) (joinIntervals (certified c3563) (joinIntervals (certified c3566) (certified c3569))))) (joinIntervals (joinIntervals (joinIntervals (certified c3572) (certified c3575)) (joinIntervals (certified c3578) (joinIntervals (certified c3581) (certified c3584)))) (joinIntervals (joinIntervals (certified c3587) (certified c3590)) (joinIntervals (certified c3593) (joinIntervals (certified c3596) (certified c3599))))))))))))

end A344146QuadLower

theorem OMA.solution : OMA.R_oeis_a344146_R1_H1_R1_H1_R1.H1 := by
  intro n hlo hhi
  by_cases small : n ≤ 19
  · exact A344146QuadLowerCore.rowsThrough19 n hlo small
  · exact A344146QuadLower.intervalRows n (by omega) (by omega)
