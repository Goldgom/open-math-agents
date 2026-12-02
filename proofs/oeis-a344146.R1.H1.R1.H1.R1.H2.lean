import OMAReductions.R_oeis_a344146_R1_H1_R1_H1_R1
import Mathlib

namespace A344146QuadUpperCore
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



-- Verbatim static function from A344146QuadUpperCoreQuadSync.lean.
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

end A344146QuadUpperCore

namespace A344146QuadUpper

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
    A344146QuadUpperCore.fastMixedCycle8192 n a b c = 2)

private theorem checkRow_sound {n row : ℕ} (h : checkRow n row = true) : rowGoal n row := by
  unfold checkRow at h
  obtain ⟨hc, hcb, hba, han, hcap, hquartic, htrace⟩ := of_decide_eq_true h
  exact ⟨hc, hcb, hba, han, A344146QuadUpperCore.fastMixedCycle8192_sound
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
private def c3601 : Cert 3601 2 0x42284209 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3603 : Cert 3603 2 0x1494062d7 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3605 : Cert 3605 2 0x1916841c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3607 : Cert 3607 2 0x28e3c5358 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3609 : Cert 3609 2 0x85305494 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3611 : Cert 3611 2 0x4935811d2 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3613 : Cert 3613 2 0xcb3c61d1 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3615 : Cert 3615 2 0x1d2647210 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3617 : Cert 3617 2 0x473ca2cd :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3619 : Cert 3619 2 0x24d44530d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3621 : Cert 3621 2 0x1464d0556 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3623 : Cert 3623 2 0x31b74724a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3625 : Cert 3625 2 0x3596810cc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3627 : Cert 3627 2 0x1ca344187 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3629 : Cert 3629 2 0x3d56c228f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3631 : Cert 3631 2 0x15168d395 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3633 : Cert 3633 2 0x146288351 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3635 : Cert 3635 2 0xd258220f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3637 : Cert 3637 2 0x48705187 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3639 : Cert 3639 2 0x28f5010c9 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3641 : Cert 3641 2 0x2904d269b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3643 : Cert 3643 2 0x4534834e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3645 : Cert 3645 2 0x191506395 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3647 : Cert 3647 2 0x875c83d0 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3649 : Cert 3649 2 0x24b6135da :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3651 : Cert 3651 2 0x28d40634f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3653 : Cert 3653 2 0x25760824a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3655 : Cert 3655 2 0x2cc445295 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3657 : Cert 3657 2 0x1136051cb :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3659 : Cert 3659 2 0xc6382352 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3661 : Cert 3661 2 0x1892c62d0 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3663 : Cert 3663 2 0x3988cd516 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3665 : Cert 3665 2 0x2d47821cd :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3667 : Cert 3667 2 0x39148418f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3669 : Cert 3669 2 0xc45c41d6 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3671 : Cert 3671 2 0x2114c11c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3673 : Cert 3673 2 0x2cf6c541a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3675 : Cert 3675 2 0xc630929e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3677 : Cert 3677 2 0x146247519 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3679 : Cert 3679 2 0x1cd38220f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3681 : Cert 3681 2 0x293581111 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3683 : Cert 3683 2 0xc838a34f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3685 : Cert 3685 2 0x877c3109 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3687 : Cert 3687 2 0x2cd80928d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3689 : Cert 3689 2 0x14c5412d6 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3691 : Cert 3691 2 0xc518225a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3693 : Cert 3693 2 0x4d61251a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3695 : Cert 3695 2 0x5a190428b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3697 : Cert 3697 2 0x14624320d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3699 : Cert 3699 2 0xcb505558 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3701 : Cert 3701 2 0x88341084 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3703 : Cert 3703 2 0x4d39155c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3705 : Cert 3705 2 0x482c3149 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3707 : Cert 3707 2 0x4428118b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3709 : Cert 3709 2 0x46506390 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3711 : Cert 3711 2 0x1cc3462d1 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3713 : Cert 3713 2 0x3504c10c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3715 : Cert 3715 2 0x10b60b494 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3717 : Cert 3717 2 0x2925c43d2 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3719 : Cert 3719 2 0x2cf44230e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3721 : Cert 3721 2 0x1473c33d3 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3723 : Cert 3723 2 0x209284192 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3725 : Cert 3725 2 0x55608395 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3727 : Cert 3727 2 0x842411cf :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3729 : Cert 3729 2 0x25168824c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3731 : Cert 3731 2 0x1c840551a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3733 : Cert 3733 2 0x446831c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3735 : Cert 3735 2 0x49684a390 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3737 : Cert 3737 2 0x44546452 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3739 : Cert 3739 2 0x3d0505292 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3741 : Cert 3741 2 0x2d26443d0 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3743 : Cert 3743 2 0x8e6cf4d7 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3745 : Cert 3745 2 0x1c95852cf :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3747 : Cert 3747 2 0x20b4cb5a0 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3749 : Cert 3749 2 0x10958110f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3751 : Cert 3751 2 0x84248253 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3753 : Cert 3753 2 0xc7208454 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3755 : Cert 3755 2 0x28b34834f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3757 : Cert 3757 2 0x254545412 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3759 : Cert 3759 2 0x495c52cd :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3761 : Cert 3761 2 0xc53861d4 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3763 : Cert 3763 2 0xc5282297 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3765 : Cert 3765 2 0x4f54c4dc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3767 : Cert 3767 2 0x8738728c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3769 : Cert 3769 2 0x3db803413 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3771 : Cert 3771 2 0x4424928d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3773 : Cert 3773 2 0x10960424a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3775 : Cert 3775 2 0x1051c82d3 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3777 : Cert 3777 2 0x45242107 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3779 : Cert 3779 2 0x14a382217 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3781 : Cert 3781 2 0x19a6c624a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3783 : Cert 3783 2 0x18d74d391 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3785 : Cert 3785 2 0x18730a455 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3787 : Cert 3787 2 0x18750118e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3789 : Cert 3789 2 0x4555843d0 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3791 : Cert 3791 2 0x1475052cc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3793 : Cert 3793 2 0xc4453515 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3795 : Cert 3795 2 0x4a3051c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3797 : Cert 3797 2 0x956c6210 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3799 : Cert 3799 2 0x5576032d4 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3801 : Cert 3801 2 0x20f40224b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3803 : Cert 3803 2 0x18c6463d2 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3805 : Cert 3805 2 0x147249312 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3807 : Cert 3807 2 0x112745453 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3809 : Cert 3809 2 0x2092c51d6 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3811 : Cert 3811 2 0x18b384209 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3813 : Cert 3813 2 0x2d558720b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3815 : Cert 3815 2 0x24d4c6212 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3817 : Cert 3817 2 0x18844334f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3819 : Cert 3819 2 0xcb503190 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3821 : Cert 3821 2 0x1484061c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3823 : Cert 3823 2 0x8d4c220c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3825 : Cert 3825 2 0x485c3149 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3827 : Cert 3827 2 0x10f408352 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3829 : Cert 3829 2 0x843c624d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3831 : Cert 3831 2 0x8d8c12d1 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3833 : Cert 3833 2 0x24b481106 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3835 : Cert 3835 2 0x14c34414f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3837 : Cert 3837 2 0x4d483496 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3839 : Cert 3839 2 0x496c2394 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3841 : Cert 3841 2 0x28c4c424b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3843 : Cert 3843 2 0x10b5c2150 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3845 : Cert 3845 2 0x24c40928b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3847 : Cert 3847 2 0x3527453d3 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3849 : Cert 3849 2 0x1896c41cb :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3851 : Cert 3851 2 0x1cc41361d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3853 : Cert 3853 2 0x24b3c51cc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3855 : Cert 3855 2 0xd99c108a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3857 : Cert 3857 2 0x1ca3c1153 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3859 : Cert 3859 2 0xc41c720e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3861 : Cert 3861 2 0x15048229f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3863 : Cert 3863 2 0x24f4c41c9 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3865 : Cert 3865 2 0x45364120b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3867 : Cert 3867 2 0x24c346394 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3869 : Cert 3869 2 0x49454d598 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3871 : Cert 3871 2 0x832831cb :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3873 : Cert 3873 2 0xc851071d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3875 : Cert 3875 2 0x25150428b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3877 : Cert 3877 2 0x894c42d1 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3879 : Cert 3879 2 0x456c93dc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3881 : Cert 3881 2 0x453646458 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3883 : Cert 3883 2 0x108542254 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3885 : Cert 3885 2 0x4638320f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3887 : Cert 3887 2 0x1aab492d1 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3889 : Cert 3889 2 0x293501151 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3891 : Cert 3891 2 0x49442251 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3893 : Cert 3893 2 0x47742350 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3895 : Cert 3895 2 0x1473ce412 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3897 : Cert 3897 2 0x49642296 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3899 : Cert 3899 2 0x35048c515 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3901 : Cert 3901 2 0x4554119a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3903 : Cert 3903 2 0x8d4410cf :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3905 : Cert 3905 2 0x14d381414 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3907 : Cert 3907 2 0xc828110f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3909 : Cert 3909 2 0x35670b30e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3911 : Cert 3911 2 0x8b60c413 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3913 : Cert 3913 2 0x93602352 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3915 : Cert 3915 2 0x148249599 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3917 : Cert 3917 2 0x9150b310 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3919 : Cert 3919 2 0x20d3cb310 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3921 : Cert 3921 2 0x55687253 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3923 : Cert 3923 2 0xd0543558 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3925 : Cert 3925 2 0x310445412 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3927 : Cert 3927 2 0x147204214 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3929 : Cert 3929 2 0x14a688257 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3931 : Cert 3931 2 0x209284257 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3933 : Cert 3933 2 0x14c7034de :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3935 : Cert 3935 2 0xc53c83d4 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3937 : Cert 3937 2 0x31374210f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3939 : Cert 3939 2 0x8554a4dc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3941 : Cert 3941 2 0x1073c62d3 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3943 : Cert 3943 2 0x71d7c73d0 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3945 : Cert 3945 2 0x2cf449353 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3947 : Cert 3947 2 0x318645296 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3949 : Cert 3949 2 0x10c34359c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3951 : Cert 3951 2 0x1462c42d3 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3953 : Cert 3953 2 0x30f4c11c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3955 : Cert 3955 2 0x149505218 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3957 : Cert 3957 2 0x846ca412 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3959 : Cert 3959 2 0x8f7411d5 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3961 : Cert 3961 2 0x434010d1 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3963 : Cert 3963 2 0x24e70120d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3965 : Cert 3965 2 0x874420ce :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3967 : Cert 3967 2 0x3926410cf :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3969 : Cert 3969 2 0x3d4589317 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3971 : Cert 3971 2 0xcf4021ca :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3973 : Cert 3973 2 0x875482cd :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3975 : Cert 3975 2 0x4390a3d6 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3977 : Cert 3977 2 0x1c94c3314 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3979 : Cert 3979 2 0x109402259 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3981 : Cert 3981 2 0x20d5482d5 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3983 : Cert 3983 2 0x854cc453 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3985 : Cert 3985 2 0x1c8304250 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3987 : Cert 3987 2 0x4758210b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3989 : Cert 3989 2 0x8e742146 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3991 : Cert 3991 2 0x1886c939a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3993 : Cert 3993 2 0x24c4c1192 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3995 : Cert 3995 2 0x10d48824c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3997 : Cert 3997 2 0x146303350 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c3999 : Cert 3999 2 0x4527c110f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4001 : Cert 4001 2 0x18b60f69b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4003 : Cert 4003 2 0xc428530e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4005 : Cert 4005 2 0x46442311 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4007 : Cert 4007 2 0x189606458 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4009 : Cert 4009 2 0x8f48120e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4011 : Cert 4011 2 0x2145493dc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4013 : Cert 4013 2 0x4420f452 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4015 : Cert 4015 2 0x5e084318d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4017 : Cert 4017 2 0x10d3c94d6 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4019 : Cert 4019 2 0x20b3c1187 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4021 : Cert 4021 2 0x841d04d8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4023 : Cert 4023 2 0x1c9401147 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4025 : Cert 4025 2 0x2945c1354 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4027 : Cert 4027 2 0x1cc5841c9 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4029 : Cert 4029 2 0x38f4042ce :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4031 : Cert 4031 2 0x18d3c32d0 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4033 : Cert 4033 2 0xc75044e1 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4035 : Cert 4035 2 0x193641419 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4037 : Cert 4037 2 0x18948a395 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4039 : Cert 4039 2 0x3d47452cf :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4041 : Cert 4041 2 0x3555c824f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4043 : Cert 4043 2 0x20a2c1146 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4045 : Cert 4045 2 0x14d40a316 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4047 : Cert 4047 2 0x85543394 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4049 : Cert 4049 2 0x4220828d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4051 : Cert 4051 2 0x146387398 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4053 : Cert 4053 2 0x10f445391 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4055 : Cert 4055 2 0x19154624e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4057 : Cert 4057 2 0x14a602213 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4059 : Cert 4059 2 0x41160318d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4061 : Cert 4061 2 0x24c54a51c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4063 : Cert 4063 2 0x1dd84110f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4065 : Cert 4065 2 0x41148520f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4067 : Cert 4067 2 0x24e5c5218 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4069 : Cert 4069 2 0x1c8241252 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4071 : Cert 4071 2 0x18a343254 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4073 : Cert 4073 2 0xc6346257 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4075 : Cert 4075 2 0x1cf4c6295 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4077 : Cert 4077 2 0x412742498 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4079 : Cert 4079 2 0x1893c3210 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4081 : Cert 4081 2 0xca40634e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4083 : Cert 4083 2 0x28b604293 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4085 : Cert 4085 2 0x433462cc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4087 : Cert 4087 2 0x873c2253 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4089 : Cert 4089 2 0x28b44a315 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4091 : Cert 4091 2 0x8938a317 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4093 : Cert 4093 2 0x24e612597 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4095 : Cert 4095 2 0x4f6c72d1 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4097 : Cert 4097 2 0x10624c414 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4099 : Cert 4099 2 0x1885c2493 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4101 : Cert 4101 2 0x47486292 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4103 : Cert 4103 2 0xcd78f413 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4105 : Cert 4105 2 0x854410d7 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4107 : Cert 4107 2 0x4348219b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4109 : Cert 4109 2 0x4c401313 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4111 : Cert 4111 2 0x4c5c5516 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4113 : Cert 4113 2 0x15b88314e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4115 : Cert 4115 2 0x472c1310 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4117 : Cert 4117 2 0x4c58d493 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4119 : Cert 4119 2 0x25168330d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4121 : Cert 4121 2 0x31360318c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4123 : Cert 4123 2 0x28d38124a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4125 : Cert 4125 2 0xc424c3d9 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4127 : Cert 4127 2 0x427c41cf :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4129 : Cert 4129 2 0x1475433d8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4131 : Cert 4131 2 0x85345392 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4133 : Cert 4133 2 0x1cf54c393 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4135 : Cert 4135 2 0x3dd7c1397 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4137 : Cert 4137 2 0xc7347516 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4139 : Cert 4139 2 0x452021cf :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4141 : Cert 4141 2 0x3504825dc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4143 : Cert 4143 2 0x4a3d1518 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4145 : Cert 4145 2 0x2d969355a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4147 : Cert 4147 2 0x15354528e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4149 : Cert 4149 2 0x24c58221c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4151 : Cert 4151 2 0xcd6413d3 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4153 : Cert 4153 2 0x1483c5354 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4155 : Cert 4155 2 0x1555c7291 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4157 : Cert 4157 2 0x1cd54a453 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4159 : Cert 4159 2 0x3126c5557 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4161 : Cert 4161 2 0x4d56505da :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4163 : Cert 4163 2 0x24d4053d6 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4165 : Cert 4165 2 0x44482352 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4167 : Cert 4167 2 0x18a44a30d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4169 : Cert 4169 2 0x3904c41cb :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4171 : Cert 4171 2 0x149341218 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4173 : Cert 4173 2 0xd158a310 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4175 : Cert 4175 2 0x14f681494 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4177 : Cert 4177 2 0x4248824a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4179 : Cert 4179 2 0x2d250318e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4181 : Cert 4181 2 0xc748149a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4183 : Cert 4183 2 0x1cf751516 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4185 : Cert 4185 2 0xca502154 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4187 : Cert 4187 2 0x24c34638f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4189 : Cert 4189 2 0x1872c1290 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4191 : Cert 4191 2 0x14b3c6254 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4193 : Cert 4193 2 0x854831ce :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4195 : Cert 4195 2 0x89382355 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4197 : Cert 4197 2 0x18e4c6350 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4199 : Cert 4199 2 0x85307251 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4201 : Cert 4201 2 0x87286556 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4203 : Cert 4203 2 0x1473c110a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4205 : Cert 4205 2 0x599683108 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4207 : Cert 4207 2 0xc63c10cc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4209 : Cert 4209 2 0x147301153 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4211 : Cert 4211 2 0x3d148630e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4213 : Cert 4213 2 0x1d264a3d2 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4215 : Cert 4215 2 0x83341187 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4217 : Cert 4217 2 0x28d68a38f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4219 : Cert 4219 2 0x3924c4198 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4221 : Cert 4221 2 0x4a48328d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4223 : Cert 4223 2 0x8320d393 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4225 : Cert 4225 2 0x297783189 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4227 : Cert 4227 2 0x516822d3 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4229 : Cert 4229 2 0x18f501187 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4231 : Cert 4231 2 0x1cd48629b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4233 : Cert 4233 2 0x18a341105 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4235 : Cert 4235 2 0x857420cf :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4237 : Cert 4237 2 0xc630e4d5 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4239 : Cert 4239 2 0x467c22cc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4241 : Cert 4241 2 0x14b64530d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4243 : Cert 4243 2 0xd158a30e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4245 : Cert 4245 2 0xd15cf51a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4247 : Cert 4247 2 0x862cb6dc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4249 : Cert 4249 2 0x1061c328b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4251 : Cert 4251 2 0x1ca711497 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4253 : Cert 4253 2 0xc52cb315 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4255 : Cert 4255 2 0x20d3c518e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4257 : Cert 4257 2 0x1472461d2 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4259 : Cert 4259 2 0x4c547311 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4261 : Cert 4261 2 0x148252517 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4263 : Cert 4263 2 0x14e3c83d5 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4265 : Cert 4265 2 0x18d6c824d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4267 : Cert 4267 2 0x42302218 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4269 : Cert 4269 2 0x1cb490453 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4271 : Cert 4271 2 0x482c32cd :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4273 : Cert 4273 2 0x147309396 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4275 : Cert 4275 2 0x5dc80a30d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4277 : Cert 4277 2 0x10a3c10da :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4279 : Cert 4279 2 0x14e445253 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4281 : Cert 4281 2 0x3d050c3d0 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4283 : Cert 4283 2 0x28f4cf6de :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4285 : Cert 4285 2 0x10530b494 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4287 : Cert 4287 2 0xc41461cd :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4289 : Cert 4289 2 0x4330724d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4291 : Cert 4291 2 0x1d258a392 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4293 : Cert 4293 2 0x1c82514d4 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4295 : Cert 4295 2 0x853823d1 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4297 : Cert 4297 2 0x2d878210f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4299 : Cert 4299 2 0x18d58e411 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4301 : Cert 4301 2 0x4525422cc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4303 : Cert 4303 2 0x8730234f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4305 : Cert 4305 2 0x45246515 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4307 : Cert 4307 2 0x18d54261c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4309 : Cert 4309 2 0x8a34a3d7 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4311 : Cert 4311 2 0x8554218e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4313 : Cert 4313 2 0x2cc3c2194 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4315 : Cert 4315 2 0x30d444209 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4317 : Cert 4317 2 0x14938b494 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4319 : Cert 4319 2 0x3945420c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4321 : Cert 4321 2 0x45574934e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4323 : Cert 4323 2 0x187403190 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4325 : Cert 4325 2 0x5060c416 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4327 : Cert 4327 2 0x3d150b3d1 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4329 : Cert 4329 2 0xcd40108e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4331 : Cert 4331 2 0x10d38224c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4333 : Cert 4333 2 0x18c44a455 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4335 : Cert 4335 2 0x14b48f45a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4337 : Cert 4337 2 0x10b389599 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4339 : Cert 4339 2 0x1125d0599 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4341 : Cert 4341 2 0x18d48b39c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4343 : Cert 4343 2 0x14720c3d2 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4345 : Cert 4345 2 0x472043d3 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4347 : Cert 4347 2 0x18728520a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4349 : Cert 4349 2 0x1064ca2cd :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4351 : Cert 4351 2 0x51b841109 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4353 : Cert 4353 2 0xc52c41db :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4355 : Cert 4355 2 0x2945ce5d8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4357 : Cert 4357 2 0x1052461d0 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4359 : Cert 4359 2 0x845420c9 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4361 : Cert 4361 2 0x1928412cf :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4363 : Cert 4363 2 0x8b38220f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4365 : Cert 4365 2 0x2ce58a316 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4367 : Cert 4367 2 0x18c6c22d1 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4369 : Cert 4369 2 0x2cf68a558 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4371 : Cert 4371 2 0x24a3c53d2 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4373 : Cert 4373 2 0x1485811c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4375 : Cert 4375 2 0x47482146 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4377 : Cert 4377 2 0x14730728f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4379 : Cert 4379 2 0x44388350 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4381 : Cert 4381 2 0x987cc4d6 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4383 : Cert 4383 2 0x4536c520a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4385 : Cert 4385 2 0x8738a453 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4387 : Cert 4387 2 0x148484497 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4389 : Cert 4389 2 0x8d48328f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4391 : Cert 4391 2 0x153501194 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4393 : Cert 4393 2 0x28d44934f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4395 : Cert 4395 2 0x24d652661 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4397 : Cert 4397 2 0xc518b499 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4399 : Cert 4399 2 0xe3943110 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4401 : Cert 4401 2 0x492811cf :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4403 : Cert 4403 2 0x18d64438f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4405 : Cert 4405 2 0x2d36c2355 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4407 : Cert 4407 2 0x1c82420d5 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4409 : Cert 4409 2 0xcf60a3d1 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4411 : Cert 4411 2 0x431c3196 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4413 : Cert 4413 2 0x1064d4597 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4415 : Cert 4415 2 0x18a7c120a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4417 : Cert 4417 2 0x1d35c4251 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4419 : Cert 4419 2 0x10b4882cd :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4421 : Cert 4421 2 0x24f4525a0 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4423 : Cert 4423 2 0x353542158 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4425 : Cert 4425 2 0x462c52db :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4427 : Cert 4427 2 0xc62d059b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4429 : Cert 4429 2 0x44384190 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4431 : Cert 4431 2 0xc564110d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4433 : Cert 4433 2 0x20a6495d9 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4435 : Cert 4435 2 0x4230214c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4437 : Cert 4437 2 0x46202214 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4439 : Cert 4439 2 0x39568314d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4441 : Cert 4441 2 0x1cf641295 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4443 : Cert 4443 2 0x217784190 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4445 : Cert 4445 2 0x1873ca412 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4447 : Cert 4447 2 0x2092c31ca :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4449 : Cert 4449 2 0x109483352 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4451 : Cert 4451 2 0x146308311 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4453 : Cert 4453 2 0x1d56423da :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4455 : Cert 4455 2 0x1c96072d0 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4457 : Cert 4457 2 0x872c23d1 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4459 : Cert 4459 2 0x14c38624d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4461 : Cert 4461 2 0xd054628f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4463 : Cert 4463 2 0x43341597 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4465 : Cert 4465 2 0x473c14d6 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4467 : Cert 4467 2 0xc930b75e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4469 : Cert 4469 2 0x1cb350493 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4471 : Cert 4471 2 0x8778318d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4473 : Cert 4473 2 0x24d488251 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4475 : Cert 4475 2 0x150503150 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4477 : Cert 4477 2 0x2156445a5 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4479 : Cert 4479 2 0x3d57082d7 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4481 : Cert 4481 2 0x1075c8353 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4483 : Cert 4483 2 0x30e3c21c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4485 : Cert 4485 2 0x8d481088 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4487 : Cert 4487 2 0x36398220e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4489 : Cert 4489 2 0x2d24cd496 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4491 : Cert 4491 2 0x24c3c31d2 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4493 : Cert 4493 2 0x213941216 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4495 : Cert 4495 2 0x1ca44834e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4497 : Cert 4497 2 0x485cd4d7 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4499 : Cert 4499 2 0x8938521b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4501 : Cert 4501 2 0x54601187 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4503 : Cert 4503 2 0x189301147 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4505 : Cert 4505 2 0xc93473d3 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4507 : Cert 4507 2 0xcd38424e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4509 : Cert 4509 2 0x24d50414e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4511 : Cert 4511 2 0x4330218e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4513 : Cert 4513 2 0x3d25ca4d8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4515 : Cert 4515 2 0xce4c3188 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4517 : Cert 4517 2 0x14b38b415 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4519 : Cert 4519 2 0x5d99c108f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4521 : Cert 4521 2 0xc51c1412 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4523 : Cert 4523 2 0x3d3607311 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4525 : Cert 4525 2 0x1886482d0 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4527 : Cert 4527 2 0x24d5d0519 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4529 : Cert 4529 2 0x4525c535e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4531 : Cert 4531 2 0x516641148 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4533 : Cert 4533 2 0x1473c110f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4535 : Cert 4535 2 0x1cb64b454 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4537 : Cert 4537 2 0x14f44518a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4539 : Cert 4539 2 0x10730620b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4541 : Cert 4541 2 0x1093022cc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4543 : Cert 4543 2 0x1ce645218 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4545 : Cert 4545 2 0x4176ca353 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4547 : Cert 4547 2 0x148481146 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4549 : Cert 4549 2 0x24b547317 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4551 : Cert 4551 2 0x49b8892d1 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4553 : Cert 4553 2 0x2ce5083d9 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4555 : Cert 4555 2 0x31568c599 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4557 : Cert 4557 2 0x462042ce :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4559 : Cert 4559 2 0x1cd38c359 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4561 : Cert 4561 2 0xc528124a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4563 : Cert 4563 2 0x2ce7012d4 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4565 : Cert 4565 2 0x50542192 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4567 : Cert 4567 2 0x1915843d1 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4569 : Cert 4569 2 0xca58210d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4571 : Cert 4571 2 0x24c54118a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4573 : Cert 4573 2 0xd05c63d8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4575 : Cert 4575 2 0x25368a2cd :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4577 : Cert 4577 2 0x457804209 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4579 : Cert 4579 2 0x14c54218a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4581 : Cert 4581 2 0x4c38a35b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4583 : Cert 4583 2 0x24f4c1115 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4585 : Cert 4585 2 0x432c8515 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4587 : Cert 4587 2 0x4d3c118d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4589 : Cert 4589 2 0x24c41049a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4591 : Cert 4591 2 0x2d054620d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4593 : Cert 4593 2 0x10b78c416 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4595 : Cert 4595 2 0xc44c138f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4597 : Cert 4597 2 0x25c80c362 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4599 : Cert 4599 2 0x4e4410c9 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4601 : Cert 4601 2 0x4750849d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4603 : Cert 4603 2 0x42105598 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4605 : Cert 4605 2 0x34f542148 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4607 : Cert 4607 2 0x3545c3155 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4609 : Cert 4609 2 0x1c92c3118 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4611 : Cert 4611 2 0x5b78a357 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4613 : Cert 4613 2 0xc648a39b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4615 : Cert 4615 2 0x1576cf498 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4617 : Cert 4617 2 0x189790661 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4619 : Cert 4619 2 0xcc44720a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4621 : Cert 4621 2 0x4545443dc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4623 : Cert 4623 2 0x29768f412 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4625 : Cert 4625 2 0x107307493 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4627 : Cert 4627 2 0x18b385210 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4629 : Cert 4629 2 0x833820d4 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4631 : Cert 4631 2 0x904c7459 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4633 : Cert 4633 2 0x1cc40320b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4635 : Cert 4635 2 0x30e4c1415 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4637 : Cert 4637 2 0x3d8783452 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4639 : Cert 4639 2 0x1c86504d5 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4641 : Cert 4641 2 0x4f6c3209 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4643 : Cert 4643 2 0x14728a34f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4645 : Cert 4645 2 0x24d4052d8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4647 : Cert 4647 2 0xc52020c5 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4649 : Cert 4649 2 0x4d680d3d3 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4651 : Cert 4651 2 0x1d258861d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4653 : Cert 4653 2 0x5454d55e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4655 : Cert 4655 2 0x1196ca559 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4657 : Cert 4657 2 0x20b4451cf :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4659 : Cert 4659 2 0x28b4851c8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4661 : Cert 4661 2 0x14f68255a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4663 : Cert 4663 2 0x1469411d6 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4665 : Cert 4665 2 0x2d160114e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4667 : Cert 4667 2 0x217614664 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4669 : Cert 4669 2 0x8c74a392 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4671 : Cert 4671 2 0x5d96c3218 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4673 : Cert 4673 2 0x105281352 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4675 : Cert 4675 2 0x4329565a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4677 : Cert 4677 2 0x4948a2d3 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4679 : Cert 4679 2 0xc9284150 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4681 : Cert 4681 2 0x28c4c310e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4683 : Cert 4683 2 0x5d868e723 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4685 : Cert 4685 2 0x147641298 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4687 : Cert 4687 2 0x18734318d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4689 : Cert 4689 2 0xd254110d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4691 : Cert 4691 2 0x31578355a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4693 : Cert 4693 2 0x25780635a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4695 : Cert 4695 2 0x2d1483311 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4697 : Cert 4697 2 0x42144257 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4699 : Cert 4699 2 0x1116451e4 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4701 : Cert 4701 2 0x83452557 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4703 : Cert 4703 2 0x482c114f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4705 : Cert 4705 2 0x2de8ca452 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4707 : Cert 4707 2 0x20e4cb411 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4709 : Cert 4709 2 0x4b40b315 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4711 : Cert 4711 2 0x190653619 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4713 : Cert 4713 2 0x1914cd3d0 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4715 : Cert 4715 2 0x1882c761a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4717 : Cert 4717 2 0x4e41045e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4719 : Cert 4719 2 0x253604199 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4721 : Cert 4721 2 0x49360724a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4723 : Cert 4723 2 0xce402393 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4725 : Cert 4725 2 0x2cf44828d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4727 : Cert 4727 2 0x395684191 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4729 : Cert 4729 2 0x28c4d4556 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4731 : Cert 4731 2 0x8534518e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4733 : Cert 4733 2 0x1c844524e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4735 : Cert 4735 2 0x4a3c935c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4737 : Cert 4737 2 0x147302153 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4739 : Cert 4739 2 0x10d48669b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4741 : Cert 4741 2 0x107248295 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4743 : Cert 4743 2 0x18e4c9355 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4745 : Cert 4745 2 0xd07843d1 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4747 : Cert 4747 2 0x1cc5c8619 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4749 : Cert 4749 2 0x4115504dd :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4751 : Cert 4751 2 0x857431cb :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4753 : Cert 4753 2 0x317804391 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4755 : Cert 4755 2 0x147484193 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4757 : Cert 4757 2 0x882d159e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4759 : Cert 4759 2 0x24b70828f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4761 : Cert 4761 2 0x1061c1556 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4763 : Cert 4763 2 0x14b387411 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4765 : Cert 4765 2 0x5566474de :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4767 : Cert 4767 2 0xd16431cc :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4769 : Cert 4769 2 0x497605397 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4771 : Cert 4771 2 0x30d444158 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4773 : Cert 4773 2 0x18d40531a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4775 : Cert 4775 2 0x1976c1149 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4777 : Cert 4777 2 0xc5481312 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4779 : Cert 4779 2 0xc43c120e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4781 : Cert 4781 2 0x1485054d6 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4783 : Cert 4783 2 0x1dd793515 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4785 : Cert 4785 2 0x435052da :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4787 : Cert 4787 2 0x44205193 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4789 : Cert 4789 2 0x24d4421ce :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4791 : Cert 4791 2 0x112744148 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4793 : Cert 4793 2 0x1cc4d4557 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4795 : Cert 4795 2 0x1c84821d7 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4797 : Cert 4797 2 0x24a40338f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4799 : Cert 4799 2 0x2d3742209 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4801 : Cert 4801 2 0xc93c23d0 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4803 : Cert 4803 2 0x10f484147 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4805 : Cert 4805 2 0x14c486558 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4807 : Cert 4807 2 0x843410c7 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4809 : Cert 4809 2 0x421452cd :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4811 : Cert 4811 2 0x34f58228d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4813 : Cert 4813 2 0x24a5861d2 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4815 : Cert 4815 2 0x65f84220b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4817 : Cert 4817 2 0x472052d7 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4819 : Cert 4819 2 0xd46c765c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4821 : Cert 4821 2 0x351842350 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4823 : Cert 4823 2 0xd0645255 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4825 : Cert 4825 2 0x453609358 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4827 : Cert 4827 2 0x20a54e51d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4829 : Cert 4829 2 0x8c5c2394 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4831 : Cert 4831 2 0x15e8524d7 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4833 : Cert 4833 2 0x914ca2d6 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4835 : Cert 4835 2 0x1525c529c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4837 : Cert 4837 2 0x1cc44124e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4839 : Cert 4839 2 0x956441d1 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4841 : Cert 4841 2 0x49d843353 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4843 : Cert 4843 2 0x4f403556 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4845 : Cert 4845 2 0x351551566 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4847 : Cert 4847 2 0x19b70b3d0 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4849 : Cert 4849 2 0x18938334f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4851 : Cert 4851 2 0x4c442458 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4853 : Cert 4853 2 0x2cd4041d1 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4855 : Cert 4855 2 0x5576c108f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4857 : Cert 4857 2 0x10a549496 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4859 : Cert 4859 2 0x4d48e599 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4861 : Cert 4861 2 0x483c61cf :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4863 : Cert 4863 2 0x4567441d9 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4865 : Cert 4865 2 0x8f5d25db :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4867 : Cert 4867 2 0x14a3412d2 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4869 : Cert 4869 2 0x24c404416 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4871 : Cert 4871 2 0x89607251 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4873 : Cert 4873 2 0x3d250a494 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4875 : Cert 4875 2 0x1cf50a41a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4877 : Cert 4877 2 0x251746517 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4879 : Cert 4879 2 0x1d580738f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4881 : Cert 4881 2 0x10770124d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4883 : Cert 4883 2 0xc92c221a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4885 : Cert 4885 2 0x1ce40c55b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4887 : Cert 4887 2 0x2158c530f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4889 : Cert 4889 2 0x2115c92d0 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4891 : Cert 4891 2 0x1463904d9 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4893 : Cert 4893 2 0x1c838230f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4895 : Cert 4895 2 0x313542311 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4897 : Cert 4897 2 0x8c643211 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4899 : Cert 4899 2 0x24b386721 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4901 : Cert 4901 2 0xc748e494 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4903 : Cert 4903 2 0x3d26c1419 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4905 : Cert 4905 2 0x195589310 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4907 : Cert 4907 2 0xc838328e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4909 : Cert 4909 2 0x4554b41e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4911 : Cert 4911 2 0x1dd781351 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4913 : Cert 4913 2 0x3d04c11cf :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4915 : Cert 4915 2 0xc72c1250 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4917 : Cert 4917 2 0x350544162 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4919 : Cert 4919 2 0x1492c20cd :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4921 : Cert 4921 2 0x476c230e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4923 : Cert 4923 2 0x2d25010ca :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4925 : Cert 4925 2 0x14e502193 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4927 : Cert 4927 2 0xc97462ce :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4929 : Cert 4929 2 0x20b302354 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4931 : Cert 4931 2 0x105412557 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4933 : Cert 4933 2 0x915c82cd :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4935 : Cert 4935 2 0x3d66c3257 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4937 : Cert 4937 2 0xc94c114a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4939 : Cert 4939 2 0x290441218 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4941 : Cert 4941 2 0x24c341391 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4943 : Cert 4943 2 0x1064c524b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4945 : Cert 4945 2 0x495c13d8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4947 : Cert 4947 2 0x18f484198 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4949 : Cert 4949 2 0x4d4c265e :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4951 : Cert 4951 2 0x14b74a310 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4953 : Cert 4953 2 0x1ca3c2113 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4955 : Cert 4955 2 0x10b44531b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4957 : Cert 4957 2 0xcb3c518b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4959 : Cert 4959 2 0x194642290 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4961 : Cert 4961 2 0x18b5c11d1 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4963 : Cert 4963 2 0x14a34f454 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4965 : Cert 4965 2 0x4668630d :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4967 : Cert 4967 2 0x45968728b :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4969 : Cert 4969 2 0x30e5c4218 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4971 : Cert 4971 2 0x1894c218c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4973 : Cert 4973 2 0xc53d059a :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4975 : Cert 4975 2 0x47a841cf :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4977 : Cert 4977 2 0x1d16813d8 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4979 : Cert 4979 2 0x435482dd :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4981 : Cert 4981 2 0x2d15cc3e1 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4983 : Cert 4983 2 0x2505c1414 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4985 : Cert 4985 2 0x1d04c2353 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4987 : Cert 4987 2 0x1135c41ca :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4989 : Cert 4989 2 0xd35c220f :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4991 : Cert 4991 2 0x1883c5255 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4993 : Cert 4993 2 0x20e3c1556 :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4995 : Cert 4995 2 0x34f49365c :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4997 : Cert 4997 2 0x4a5862df :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def c4999 : Cert 4999 2 0x1cf4492cd :=
  ⟨(), by rw [packedWitness.choose_spec]; decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem intervalRows : ∀ n : ℕ, 3601 ≤ n → n < 5001 →
    rowGoal n (packedRow n) :=
  (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c3601) (certified c3603)) (joinIntervals (certified c3605) (joinIntervals (certified c3607) (certified c3609)))) (joinIntervals (joinIntervals (certified c3611) (certified c3613)) (joinIntervals (certified c3615) (joinIntervals (certified c3617) (certified c3619))))) (joinIntervals (joinIntervals (joinIntervals (certified c3621) (certified c3623)) (joinIntervals (certified c3625) (joinIntervals (certified c3627) (certified c3629)))) (joinIntervals (joinIntervals (certified c3631) (joinIntervals (certified c3633) (certified c3635))) (joinIntervals (certified c3637) (joinIntervals (certified c3639) (certified c3641)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c3643) (certified c3645)) (joinIntervals (certified c3647) (joinIntervals (certified c3649) (certified c3651)))) (joinIntervals (joinIntervals (certified c3653) (joinIntervals (certified c3655) (certified c3657))) (joinIntervals (certified c3659) (joinIntervals (certified c3661) (certified c3663))))) (joinIntervals (joinIntervals (joinIntervals (certified c3665) (certified c3667)) (joinIntervals (certified c3669) (joinIntervals (certified c3671) (certified c3673)))) (joinIntervals (joinIntervals (certified c3675) (joinIntervals (certified c3677) (certified c3679))) (joinIntervals (certified c3681) (joinIntervals (certified c3683) (certified c3685))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c3687) (certified c3689)) (joinIntervals (certified c3691) (joinIntervals (certified c3693) (certified c3695)))) (joinIntervals (joinIntervals (certified c3697) (joinIntervals (certified c3699) (certified c3701))) (joinIntervals (certified c3703) (joinIntervals (certified c3705) (certified c3707))))) (joinIntervals (joinIntervals (joinIntervals (certified c3709) (certified c3711)) (joinIntervals (certified c3713) (joinIntervals (certified c3715) (certified c3717)))) (joinIntervals (joinIntervals (certified c3719) (joinIntervals (certified c3721) (certified c3723))) (joinIntervals (certified c3725) (joinIntervals (certified c3727) (certified c3729)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c3731) (certified c3733)) (joinIntervals (certified c3735) (joinIntervals (certified c3737) (certified c3739)))) (joinIntervals (joinIntervals (certified c3741) (joinIntervals (certified c3743) (certified c3745))) (joinIntervals (certified c3747) (joinIntervals (certified c3749) (certified c3751))))) (joinIntervals (joinIntervals (joinIntervals (certified c3753) (certified c3755)) (joinIntervals (certified c3757) (joinIntervals (certified c3759) (certified c3761)))) (joinIntervals (joinIntervals (certified c3763) (joinIntervals (certified c3765) (certified c3767))) (joinIntervals (certified c3769) (joinIntervals (certified c3771) (certified c3773)))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c3775) (certified c3777)) (joinIntervals (certified c3779) (joinIntervals (certified c3781) (certified c3783)))) (joinIntervals (joinIntervals (certified c3785) (joinIntervals (certified c3787) (certified c3789))) (joinIntervals (certified c3791) (joinIntervals (certified c3793) (certified c3795))))) (joinIntervals (joinIntervals (joinIntervals (certified c3797) (certified c3799)) (joinIntervals (certified c3801) (joinIntervals (certified c3803) (certified c3805)))) (joinIntervals (joinIntervals (certified c3807) (joinIntervals (certified c3809) (certified c3811))) (joinIntervals (certified c3813) (joinIntervals (certified c3815) (certified c3817)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c3819) (certified c3821)) (joinIntervals (certified c3823) (joinIntervals (certified c3825) (certified c3827)))) (joinIntervals (joinIntervals (certified c3829) (joinIntervals (certified c3831) (certified c3833))) (joinIntervals (certified c3835) (joinIntervals (certified c3837) (certified c3839))))) (joinIntervals (joinIntervals (joinIntervals (certified c3841) (certified c3843)) (joinIntervals (certified c3845) (joinIntervals (certified c3847) (certified c3849)))) (joinIntervals (joinIntervals (certified c3851) (joinIntervals (certified c3853) (certified c3855))) (joinIntervals (certified c3857) (joinIntervals (certified c3859) (certified c3861))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c3863) (certified c3865)) (joinIntervals (certified c3867) (joinIntervals (certified c3869) (certified c3871)))) (joinIntervals (joinIntervals (certified c3873) (joinIntervals (certified c3875) (certified c3877))) (joinIntervals (certified c3879) (joinIntervals (certified c3881) (certified c3883))))) (joinIntervals (joinIntervals (joinIntervals (certified c3885) (certified c3887)) (joinIntervals (certified c3889) (joinIntervals (certified c3891) (certified c3893)))) (joinIntervals (joinIntervals (certified c3895) (joinIntervals (certified c3897) (certified c3899))) (joinIntervals (certified c3901) (joinIntervals (certified c3903) (certified c3905)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c3907) (certified c3909)) (joinIntervals (certified c3911) (joinIntervals (certified c3913) (certified c3915)))) (joinIntervals (joinIntervals (certified c3917) (joinIntervals (certified c3919) (certified c3921))) (joinIntervals (certified c3923) (joinIntervals (certified c3925) (certified c3927))))) (joinIntervals (joinIntervals (joinIntervals (certified c3929) (certified c3931)) (joinIntervals (certified c3933) (joinIntervals (certified c3935) (certified c3937)))) (joinIntervals (joinIntervals (certified c3939) (joinIntervals (certified c3941) (certified c3943))) (joinIntervals (certified c3945) (joinIntervals (certified c3947) (certified c3949))))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c3951) (certified c3953)) (joinIntervals (certified c3955) (joinIntervals (certified c3957) (certified c3959)))) (joinIntervals (joinIntervals (certified c3961) (certified c3963)) (joinIntervals (certified c3965) (joinIntervals (certified c3967) (certified c3969))))) (joinIntervals (joinIntervals (joinIntervals (certified c3971) (certified c3973)) (joinIntervals (certified c3975) (joinIntervals (certified c3977) (certified c3979)))) (joinIntervals (joinIntervals (certified c3981) (joinIntervals (certified c3983) (certified c3985))) (joinIntervals (certified c3987) (joinIntervals (certified c3989) (certified c3991)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c3993) (certified c3995)) (joinIntervals (certified c3997) (joinIntervals (certified c3999) (certified c4001)))) (joinIntervals (joinIntervals (certified c4003) (joinIntervals (certified c4005) (certified c4007))) (joinIntervals (certified c4009) (joinIntervals (certified c4011) (certified c4013))))) (joinIntervals (joinIntervals (joinIntervals (certified c4015) (certified c4017)) (joinIntervals (certified c4019) (joinIntervals (certified c4021) (certified c4023)))) (joinIntervals (joinIntervals (certified c4025) (joinIntervals (certified c4027) (certified c4029))) (joinIntervals (certified c4031) (joinIntervals (certified c4033) (certified c4035))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c4037) (certified c4039)) (joinIntervals (certified c4041) (joinIntervals (certified c4043) (certified c4045)))) (joinIntervals (joinIntervals (certified c4047) (joinIntervals (certified c4049) (certified c4051))) (joinIntervals (certified c4053) (joinIntervals (certified c4055) (certified c4057))))) (joinIntervals (joinIntervals (joinIntervals (certified c4059) (certified c4061)) (joinIntervals (certified c4063) (joinIntervals (certified c4065) (certified c4067)))) (joinIntervals (joinIntervals (certified c4069) (joinIntervals (certified c4071) (certified c4073))) (joinIntervals (certified c4075) (joinIntervals (certified c4077) (certified c4079)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c4081) (certified c4083)) (joinIntervals (certified c4085) (joinIntervals (certified c4087) (certified c4089)))) (joinIntervals (joinIntervals (certified c4091) (joinIntervals (certified c4093) (certified c4095))) (joinIntervals (certified c4097) (joinIntervals (certified c4099) (certified c4101))))) (joinIntervals (joinIntervals (joinIntervals (certified c4103) (certified c4105)) (joinIntervals (certified c4107) (joinIntervals (certified c4109) (certified c4111)))) (joinIntervals (joinIntervals (certified c4113) (joinIntervals (certified c4115) (certified c4117))) (joinIntervals (certified c4119) (joinIntervals (certified c4121) (certified c4123)))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c4125) (certified c4127)) (joinIntervals (certified c4129) (joinIntervals (certified c4131) (certified c4133)))) (joinIntervals (joinIntervals (certified c4135) (joinIntervals (certified c4137) (certified c4139))) (joinIntervals (certified c4141) (joinIntervals (certified c4143) (certified c4145))))) (joinIntervals (joinIntervals (joinIntervals (certified c4147) (certified c4149)) (joinIntervals (certified c4151) (joinIntervals (certified c4153) (certified c4155)))) (joinIntervals (joinIntervals (certified c4157) (joinIntervals (certified c4159) (certified c4161))) (joinIntervals (certified c4163) (joinIntervals (certified c4165) (certified c4167)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c4169) (certified c4171)) (joinIntervals (certified c4173) (joinIntervals (certified c4175) (certified c4177)))) (joinIntervals (joinIntervals (certified c4179) (joinIntervals (certified c4181) (certified c4183))) (joinIntervals (certified c4185) (joinIntervals (certified c4187) (certified c4189))))) (joinIntervals (joinIntervals (joinIntervals (certified c4191) (certified c4193)) (joinIntervals (certified c4195) (joinIntervals (certified c4197) (certified c4199)))) (joinIntervals (joinIntervals (certified c4201) (joinIntervals (certified c4203) (certified c4205))) (joinIntervals (certified c4207) (joinIntervals (certified c4209) (certified c4211))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c4213) (certified c4215)) (joinIntervals (certified c4217) (joinIntervals (certified c4219) (certified c4221)))) (joinIntervals (joinIntervals (certified c4223) (joinIntervals (certified c4225) (certified c4227))) (joinIntervals (certified c4229) (joinIntervals (certified c4231) (certified c4233))))) (joinIntervals (joinIntervals (joinIntervals (certified c4235) (certified c4237)) (joinIntervals (certified c4239) (joinIntervals (certified c4241) (certified c4243)))) (joinIntervals (joinIntervals (certified c4245) (joinIntervals (certified c4247) (certified c4249))) (joinIntervals (certified c4251) (joinIntervals (certified c4253) (certified c4255)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c4257) (certified c4259)) (joinIntervals (certified c4261) (joinIntervals (certified c4263) (certified c4265)))) (joinIntervals (joinIntervals (certified c4267) (joinIntervals (certified c4269) (certified c4271))) (joinIntervals (certified c4273) (joinIntervals (certified c4275) (certified c4277))))) (joinIntervals (joinIntervals (joinIntervals (certified c4279) (certified c4281)) (joinIntervals (certified c4283) (joinIntervals (certified c4285) (certified c4287)))) (joinIntervals (joinIntervals (certified c4289) (joinIntervals (certified c4291) (certified c4293))) (joinIntervals (certified c4295) (joinIntervals (certified c4297) (certified c4299)))))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c4301) (certified c4303)) (joinIntervals (certified c4305) (joinIntervals (certified c4307) (certified c4309)))) (joinIntervals (joinIntervals (certified c4311) (certified c4313)) (joinIntervals (certified c4315) (joinIntervals (certified c4317) (certified c4319))))) (joinIntervals (joinIntervals (joinIntervals (certified c4321) (certified c4323)) (joinIntervals (certified c4325) (joinIntervals (certified c4327) (certified c4329)))) (joinIntervals (joinIntervals (certified c4331) (joinIntervals (certified c4333) (certified c4335))) (joinIntervals (certified c4337) (joinIntervals (certified c4339) (certified c4341)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c4343) (certified c4345)) (joinIntervals (certified c4347) (joinIntervals (certified c4349) (certified c4351)))) (joinIntervals (joinIntervals (certified c4353) (joinIntervals (certified c4355) (certified c4357))) (joinIntervals (certified c4359) (joinIntervals (certified c4361) (certified c4363))))) (joinIntervals (joinIntervals (joinIntervals (certified c4365) (certified c4367)) (joinIntervals (certified c4369) (joinIntervals (certified c4371) (certified c4373)))) (joinIntervals (joinIntervals (certified c4375) (joinIntervals (certified c4377) (certified c4379))) (joinIntervals (certified c4381) (joinIntervals (certified c4383) (certified c4385))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c4387) (certified c4389)) (joinIntervals (certified c4391) (joinIntervals (certified c4393) (certified c4395)))) (joinIntervals (joinIntervals (certified c4397) (joinIntervals (certified c4399) (certified c4401))) (joinIntervals (certified c4403) (joinIntervals (certified c4405) (certified c4407))))) (joinIntervals (joinIntervals (joinIntervals (certified c4409) (certified c4411)) (joinIntervals (certified c4413) (joinIntervals (certified c4415) (certified c4417)))) (joinIntervals (joinIntervals (certified c4419) (joinIntervals (certified c4421) (certified c4423))) (joinIntervals (certified c4425) (joinIntervals (certified c4427) (certified c4429)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c4431) (certified c4433)) (joinIntervals (certified c4435) (joinIntervals (certified c4437) (certified c4439)))) (joinIntervals (joinIntervals (certified c4441) (joinIntervals (certified c4443) (certified c4445))) (joinIntervals (certified c4447) (joinIntervals (certified c4449) (certified c4451))))) (joinIntervals (joinIntervals (joinIntervals (certified c4453) (certified c4455)) (joinIntervals (certified c4457) (joinIntervals (certified c4459) (certified c4461)))) (joinIntervals (joinIntervals (certified c4463) (joinIntervals (certified c4465) (certified c4467))) (joinIntervals (certified c4469) (joinIntervals (certified c4471) (certified c4473)))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c4475) (certified c4477)) (joinIntervals (certified c4479) (joinIntervals (certified c4481) (certified c4483)))) (joinIntervals (joinIntervals (certified c4485) (joinIntervals (certified c4487) (certified c4489))) (joinIntervals (certified c4491) (joinIntervals (certified c4493) (certified c4495))))) (joinIntervals (joinIntervals (joinIntervals (certified c4497) (certified c4499)) (joinIntervals (certified c4501) (joinIntervals (certified c4503) (certified c4505)))) (joinIntervals (joinIntervals (certified c4507) (joinIntervals (certified c4509) (certified c4511))) (joinIntervals (certified c4513) (joinIntervals (certified c4515) (certified c4517)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c4519) (certified c4521)) (joinIntervals (certified c4523) (joinIntervals (certified c4525) (certified c4527)))) (joinIntervals (joinIntervals (certified c4529) (joinIntervals (certified c4531) (certified c4533))) (joinIntervals (certified c4535) (joinIntervals (certified c4537) (certified c4539))))) (joinIntervals (joinIntervals (joinIntervals (certified c4541) (certified c4543)) (joinIntervals (certified c4545) (joinIntervals (certified c4547) (certified c4549)))) (joinIntervals (joinIntervals (certified c4551) (joinIntervals (certified c4553) (certified c4555))) (joinIntervals (certified c4557) (joinIntervals (certified c4559) (certified c4561))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c4563) (certified c4565)) (joinIntervals (certified c4567) (joinIntervals (certified c4569) (certified c4571)))) (joinIntervals (joinIntervals (certified c4573) (joinIntervals (certified c4575) (certified c4577))) (joinIntervals (certified c4579) (joinIntervals (certified c4581) (certified c4583))))) (joinIntervals (joinIntervals (joinIntervals (certified c4585) (certified c4587)) (joinIntervals (certified c4589) (joinIntervals (certified c4591) (certified c4593)))) (joinIntervals (joinIntervals (certified c4595) (joinIntervals (certified c4597) (certified c4599))) (joinIntervals (certified c4601) (joinIntervals (certified c4603) (certified c4605)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c4607) (certified c4609)) (joinIntervals (certified c4611) (joinIntervals (certified c4613) (certified c4615)))) (joinIntervals (joinIntervals (certified c4617) (joinIntervals (certified c4619) (certified c4621))) (joinIntervals (certified c4623) (joinIntervals (certified c4625) (certified c4627))))) (joinIntervals (joinIntervals (joinIntervals (certified c4629) (certified c4631)) (joinIntervals (certified c4633) (joinIntervals (certified c4635) (certified c4637)))) (joinIntervals (joinIntervals (certified c4639) (joinIntervals (certified c4641) (certified c4643))) (joinIntervals (certified c4645) (joinIntervals (certified c4647) (certified c4649))))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c4651) (certified c4653)) (joinIntervals (certified c4655) (joinIntervals (certified c4657) (certified c4659)))) (joinIntervals (joinIntervals (certified c4661) (certified c4663)) (joinIntervals (certified c4665) (joinIntervals (certified c4667) (certified c4669))))) (joinIntervals (joinIntervals (joinIntervals (certified c4671) (certified c4673)) (joinIntervals (certified c4675) (joinIntervals (certified c4677) (certified c4679)))) (joinIntervals (joinIntervals (certified c4681) (joinIntervals (certified c4683) (certified c4685))) (joinIntervals (certified c4687) (joinIntervals (certified c4689) (certified c4691)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c4693) (certified c4695)) (joinIntervals (certified c4697) (joinIntervals (certified c4699) (certified c4701)))) (joinIntervals (joinIntervals (certified c4703) (joinIntervals (certified c4705) (certified c4707))) (joinIntervals (certified c4709) (joinIntervals (certified c4711) (certified c4713))))) (joinIntervals (joinIntervals (joinIntervals (certified c4715) (certified c4717)) (joinIntervals (certified c4719) (joinIntervals (certified c4721) (certified c4723)))) (joinIntervals (joinIntervals (certified c4725) (joinIntervals (certified c4727) (certified c4729))) (joinIntervals (certified c4731) (joinIntervals (certified c4733) (certified c4735))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c4737) (certified c4739)) (joinIntervals (certified c4741) (joinIntervals (certified c4743) (certified c4745)))) (joinIntervals (joinIntervals (certified c4747) (joinIntervals (certified c4749) (certified c4751))) (joinIntervals (certified c4753) (joinIntervals (certified c4755) (certified c4757))))) (joinIntervals (joinIntervals (joinIntervals (certified c4759) (certified c4761)) (joinIntervals (certified c4763) (joinIntervals (certified c4765) (certified c4767)))) (joinIntervals (joinIntervals (certified c4769) (joinIntervals (certified c4771) (certified c4773))) (joinIntervals (certified c4775) (joinIntervals (certified c4777) (certified c4779)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c4781) (certified c4783)) (joinIntervals (certified c4785) (joinIntervals (certified c4787) (certified c4789)))) (joinIntervals (joinIntervals (certified c4791) (joinIntervals (certified c4793) (certified c4795))) (joinIntervals (certified c4797) (joinIntervals (certified c4799) (certified c4801))))) (joinIntervals (joinIntervals (joinIntervals (certified c4803) (certified c4805)) (joinIntervals (certified c4807) (joinIntervals (certified c4809) (certified c4811)))) (joinIntervals (joinIntervals (certified c4813) (joinIntervals (certified c4815) (certified c4817))) (joinIntervals (certified c4819) (joinIntervals (certified c4821) (certified c4823)))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c4825) (certified c4827)) (joinIntervals (certified c4829) (joinIntervals (certified c4831) (certified c4833)))) (joinIntervals (joinIntervals (certified c4835) (joinIntervals (certified c4837) (certified c4839))) (joinIntervals (certified c4841) (joinIntervals (certified c4843) (certified c4845))))) (joinIntervals (joinIntervals (joinIntervals (certified c4847) (certified c4849)) (joinIntervals (certified c4851) (joinIntervals (certified c4853) (certified c4855)))) (joinIntervals (joinIntervals (certified c4857) (joinIntervals (certified c4859) (certified c4861))) (joinIntervals (certified c4863) (joinIntervals (certified c4865) (certified c4867)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c4869) (certified c4871)) (joinIntervals (certified c4873) (joinIntervals (certified c4875) (certified c4877)))) (joinIntervals (joinIntervals (certified c4879) (joinIntervals (certified c4881) (certified c4883))) (joinIntervals (certified c4885) (joinIntervals (certified c4887) (certified c4889))))) (joinIntervals (joinIntervals (joinIntervals (certified c4891) (certified c4893)) (joinIntervals (certified c4895) (joinIntervals (certified c4897) (certified c4899)))) (joinIntervals (joinIntervals (certified c4901) (joinIntervals (certified c4903) (certified c4905))) (joinIntervals (certified c4907) (joinIntervals (certified c4909) (certified c4911))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c4913) (certified c4915)) (joinIntervals (certified c4917) (joinIntervals (certified c4919) (certified c4921)))) (joinIntervals (joinIntervals (certified c4923) (joinIntervals (certified c4925) (certified c4927))) (joinIntervals (certified c4929) (joinIntervals (certified c4931) (certified c4933))))) (joinIntervals (joinIntervals (joinIntervals (certified c4935) (certified c4937)) (joinIntervals (certified c4939) (joinIntervals (certified c4941) (certified c4943)))) (joinIntervals (joinIntervals (certified c4945) (joinIntervals (certified c4947) (certified c4949))) (joinIntervals (certified c4951) (joinIntervals (certified c4953) (certified c4955)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (certified c4957) (certified c4959)) (joinIntervals (certified c4961) (joinIntervals (certified c4963) (certified c4965)))) (joinIntervals (joinIntervals (certified c4967) (joinIntervals (certified c4969) (certified c4971))) (joinIntervals (certified c4973) (joinIntervals (certified c4975) (certified c4977))))) (joinIntervals (joinIntervals (joinIntervals (certified c4979) (certified c4981)) (joinIntervals (certified c4983) (joinIntervals (certified c4985) (certified c4987)))) (joinIntervals (joinIntervals (certified c4989) (joinIntervals (certified c4991) (certified c4993))) (joinIntervals (certified c4995) (joinIntervals (certified c4997) (certified c4999)))))))))))

end A344146QuadUpper

theorem OMA.solution : OMA.R_oeis_a344146_R1_H1_R1_H1_R1.H2 := by
  intro n hlo hhi
  exact A344146QuadUpper.intervalRows n (by omega) (by omega)
