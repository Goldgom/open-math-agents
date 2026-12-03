import OMAReductions.R_oeis_a344146_R1_H1_R1_H2_R1

namespace A344146H2BezoutRow5000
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

private theorem coprime_from_checkpoint_word {n a b c j out : ℕ}
    (hTrace : AdjoinRoot.mk (penta n a b c) (poly out) =
      AdjoinRoot.mk (penta n a b c) X ^ (2^j))
    (hsmall : IsCoprime (penta n a b c) (poly (out ^^^ 2))) :
    IsCoprime (penta n a b c) (X ^ (2^j) - X) := by
  let f := penta n a b c
  let mk := AdjoinRoot.mk f
  let g : (ZMod 2)[X] := X^(2^j) - X
  let r := poly (out ^^^ 2)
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

/-- Distinct prime divisors in reverse order give increasing checkpoint exponents. -/
def checkpointSchedule (n : ℕ) : List ℕ :=
  (n.primeFactorsList.eraseDups.reverse).map (n / ·)

theorem checkpointSchedule_has_prime {n q : ℕ} (hn : n ≠ 0)
    (hq : q.Prime) (hdiv : q ∣ n) : n/q ∈ checkpointSchedule n := by
  unfold checkpointSchedule
  exact List.mem_map.mpr ⟨q, List.mem_reverse.mpr
    (List.mem_eraseDups.mpr ((Nat.mem_primeFactorsList_iff_dvd hn hq).mpr hdiv)), rfl⟩


-- Verbatim static function from UltraScoutPentaQuadSync.lean.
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



private theorem checkedCheckpointWord
    {width2 width4 n a b c previous j z out : ℕ} {dilate2 dilate4 : ℕ → ℕ}
    (hsem2 : DilationSpec 2 width2 dilate2) (hsem4 : DilationSpec 4 width4 dilate4)
    (hn2 : n ≤ width2) (hn4 : n ≤ width4)
    (hb : b ≤ a) (hc : c ≤ a) (ha : 4*a ≤ n)
    (horder : previous ≤ j) (hz : z < 2^n)
    (hpre : AdjoinRoot.mk (penta n a b c) (poly z) =
      AdjoinRoot.mk (penta n a b c) X ^ (2^previous))
    (htrace : mixedTraceFrom dilate2 dilate4 n a b c (j-previous) z = out) :
    out < 2^n ∧ AdjoinRoot.mk (penta n a b c) (poly out) =
      AdjoinRoot.mk (penta n a b c) X ^ (2^j) := by
  obtain ⟨hbound, hstep⟩ := mixedTraceFrom_sound hsem2 hsem4 hn2 hn4 hb hc ha
    (j := j-previous) hz
  change mixedTraceFrom dilate2 dilate4 n a b c (j-previous) z < 2^n at hbound
  change AdjoinRoot.mk (penta n a b c)
    (poly (mixedTraceFrom dilate2 dilate4 n a b c (j-previous) z)) = _ at hstep
  rw [htrace] at hbound hstep
  exact ⟨hbound, by rw [hstep, hpre, ← pow_mul, ← pow_add, Nat.add_sub_of_le horder]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def trace1000 : {_u : Unit // mixedTraceFrom Twofold.dil2_8192 dil4_8192
    5000 17 15 7 (1000 - 0) 0x2 = 0xc887ed8260e54fe056b17aab90ec580b212890b413d181c893a2615af35ad7e7893c4ca520bc714bf3012b48dd858316e6b893dd9f1857756e420355fed717323b0d1cd9592b0467eee6a070fc10e5d7d1255d6848b28090b47e677ff1d2a88187c04718195a1328abc6cd511ce41dbe03833d6e951a29ef29e8aff54c16457745c2626801b0b9fcf7bfe9da30cce4dc6d522bef3afd0d4c4cd1819abf9f100866ecf9408fd8b4f7bc2a8b6fa6e837f9e55d4b2092f255ee53852e0a23da8ad1f08bec8cd5e163a3f2f3a7b4c7a43fd85c755dcb697afdf5ead08f4c88975ae58374873ddfb1e074f2c6de5724a4f2c6e75de2981a18fc15026c80f362292747697d0de4ea09e22d9bfc1bca4a38dca7aa9c5defa702218c6c5179597306ab34a309e027c8a33487dc865ad01eed34e4aa1faa24c42d636d9bf018e33afeb62470086d14df23a4dea1c612175c2256c59a2baddfbf8443501594f5944500ae0ff7b3914755e1e6365932c6e8f57e548e48f736356844370aa541d98eaf2fc2023fa980239aa5b7bae986d598ffb189a63669d11467c1fc6f55731e4f6d70c0faab11a1483cecd4174dc6cf6664c0e6b70b575dba8c56374c6918c5028fda154c9966a13abb519cb7893d9523d34d4cb8560832b88e690a5fd765b5569884d9b5b4ec813095ce6232a3f56d28eed7332e973b6594d5e9cf35cfa2135a8046ba1fbdc2ae8bb767bbef107f2cb0dbeeda4fc1c1a4721222ffb8f7a7caeea0e25f2efa36a98f20e8e64ca17640d31a9f9a07e425a04427f9b0a9398a36691ccf6772abac7a654d0f029f40480839d74d8a02014848ca370eac62e3a98c79b31cfecd04661727e17c42b339f13cbd26ba7f296a} :=
  ⟨(), by decide +kernel⟩

def checkpoint5000_1000R : Nat := 0xc887ed8260e54fe056b17aab90ec580b212890b413d181c893a2615af35ad7e7893c4ca520bc714bf3012b48dd858316e6b893dd9f1857756e420355fed717323b0d1cd9592b0467eee6a070fc10e5d7d1255d6848b28090b47e677ff1d2a88187c04718195a1328abc6cd511ce41dbe03833d6e951a29ef29e8aff54c16457745c2626801b0b9fcf7bfe9da30cce4dc6d522bef3afd0d4c4cd1819abf9f100866ecf9408fd8b4f7bc2a8b6fa6e837f9e55d4b2092f255ee53852e0a23da8ad1f08bec8cd5e163a3f2f3a7b4c7a43fd85c755dcb697afdf5ead08f4c88975ae58374873ddfb1e074f2c6de5724a4f2c6e75de2981a18fc15026c80f362292747697d0de4ea09e22d9bfc1bca4a38dca7aa9c5defa702218c6c5179597306ab34a309e027c8a33487dc865ad01eed34e4aa1faa24c42d636d9bf018e33afeb62470086d14df23a4dea1c612175c2256c59a2baddfbf8443501594f5944500ae0ff7b3914755e1e6365932c6e8f57e548e48f736356844370aa541d98eaf2fc2023fa980239aa5b7bae986d598ffb189a63669d11467c1fc6f55731e4f6d70c0faab11a1483cecd4174dc6cf6664c0e6b70b575dba8c56374c6918c5028fda154c9966a13abb519cb7893d9523d34d4cb8560832b88e690a5fd765b5569884d9b5b4ec813095ce6232a3f56d28eed7332e973b6594d5e9cf35cfa2135a8046ba1fbdc2ae8bb767bbef107f2cb0dbeeda4fc1c1a4721222ffb8f7a7caeea0e25f2efa36a98f20e8e64ca17640d31a9f9a07e425a04427f9b0a9398a36691ccf6772abac7a654d0f029f40480839d74d8a02014848ca370eac62e3a98c79b31cfecd04661727e17c42b339f13cbd26ba7f296a ^^^ 2
def checkpoint5000_1000S : Nat := 0x62ec0e4ac67128b99590a54532e991c6b6bf0d5f597265caa80a85429e7e6754775dcbafb477b767d0e39271178a2e6f1169fa4f345704df50c5f2c75393712f88a503a2410b5ab4c31a759c37a51e8d49dfd4eccf27394fc0df7b2b390f73685828fd531787a5f14f7d3bfd0aea4552d4faa103027a9bc85b857df9c0826ba8feea0152dc693796e1cba4d9f8541dd059f9c434a2a6c7acc9c134cc88b9c7a5ce8f8d5251be623bab0c87a35ed1d18ea2d25f11002ca4415cbd68d549505c11271bc20464a6e23130b906b67b2704b60a2f6ead90e178f018cfdbcf52bf5b3e686fe80ea0a9e125756463a8573e3753b646951f953f7161efda616640b28ec410ecbf43160ce8121333559e3f8e819e62a9820fc193307b8a275262f923cea73f1aa8dab3417d24f4e1887dd84f9049cc3a6f63e5af9709d969ba8830cbf9bfee1b942cfcb2ab9cf3d779da7adb20225b1fbc906e94b5cfb15c9f676f0a58c892b2fba2127cd886317b120d32a2b7c8e376074fa95766c56279438e6a320c67f7a8b685300ffc582c6a1672ad36f4adb5d4adaa9fd11265040537cfee9c3fb5a391780c0c8c2374d32dd943a4e5dc9d030b392764bc505562dd60098c31e408e34f2fae6d20920e1c8525d644493f07e3214f6336c128e73e4f77053f56c6f01d8b2e6b86906f50456f1e305d6c480d870be82d17a473fb185992587e5620a9e9f58d768eb65738ef1ebd9a2c1704233dae7a40c30b7d0f654b0102d54ed64b3de52107c0649ceb79c83c3ce1ece4367f8905f4b192f3fc429c43a33de1de653e380ba0906935bd373e7807bf1a34e507cd844cfff586a6598ce32aef385449cbf42865286f1761741bdc1fc1033a6149
def checkpoint5000_1000T : Nat := 0x897e168759af30cc37703160dc51fde3d87118dd6ca6dce30eb7e2869e183789d2cd6bb79f3320c6d07a81ba2e5d00c3888fee1400ebd11a79c4d42d6dc79a6fa0c970d7494653093dfde3069bf84b1f5d5d3780aa1d6783296c9adfe3b2c3e795fdfd057569bbe64628c08b3b6c1e9767c7f1da3b179e355436790d2f89a5310114cb51a3723a44d6430601e01e1b1e5dd18d5d185554e477fe31aeacf4e5a6c9465301e5803ce7d5c8af8c618c732bf3f45f1825e1a0475e1bda3ee1f855df2f1703fc12b728df51b9a9db6add794650198272fa4e8dca3a4444275f8f6549ae6a7f96482319971ea200d85bc866889dea8df64cee25480475a87ade77355c202d908d08eb60ebef70839859fcff4b617a0623602020c76e04cfb56bcee1fb0042db69759f5e9381b5f420533be025f44115d9f36ba7d4aa0ec10f9232481a639bf04e2ce6e790a16a5c0d4438fa07a800c7901f6b97064c6ff9b76d96442e3c0fb3a44251c3c8f36f668c873f64d492ace50d295f84d5be4d3abc2866ae55423f3b5a525ce3b609c444593feaeafd4bd56a995e51ba0df60a2707fc775a1fb403e6834979386ef84495d48d3bd466c1540e67918b5e90a393c92c3eb5fb1851838d9caf38ee38564e310cc9f610b034984ac2fcab1fed262c0a010da45846badee371be8376c1d2415bb8dc77a0c4b7952e2a7c1e1a4f4fef0fdb25340c372c58fd8ea75e72ddbc2ea51b34d20ab806cb51a9c4bb73beb14f89ca76df4a316f486fbad820a15c3d30cf878d1c567f72a103594a23baba8158f418ac249e2e90da9dda63ec0d3c464cac3adbc6aae9b1fb89e9f1b212bcf60ea8263d52a3fefe6b739cc5dca5c6b62727a1a75c3252a5
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def checkpoint5000_1000Cert : {_u : Unit // bezoutValue 1250 5000 17 15 7 checkpoint5000_1000R checkpoint5000_1000S checkpoint5000_1000T = 1} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 50000 in
theorem checkpoint5000_1000Coprime : IsCoprime (penta 5000 17 15 7) (poly checkpoint5000_1000R) :=
  bezout_coprime (fuel := 1250) (s := checkpoint5000_1000S) (t := checkpoint5000_1000T)
    (by decide +kernel) checkpoint5000_1000Cert.property

set_option maxRecDepth 50000 in
private theorem trace1000_sound :
    0xc887ed8260e54fe056b17aab90ec580b212890b413d181c893a2615af35ad7e7893c4ca520bc714bf3012b48dd858316e6b893dd9f1857756e420355fed717323b0d1cd9592b0467eee6a070fc10e5d7d1255d6848b28090b47e677ff1d2a88187c04718195a1328abc6cd511ce41dbe03833d6e951a29ef29e8aff54c16457745c2626801b0b9fcf7bfe9da30cce4dc6d522bef3afd0d4c4cd1819abf9f100866ecf9408fd8b4f7bc2a8b6fa6e837f9e55d4b2092f255ee53852e0a23da8ad1f08bec8cd5e163a3f2f3a7b4c7a43fd85c755dcb697afdf5ead08f4c88975ae58374873ddfb1e074f2c6de5724a4f2c6e75de2981a18fc15026c80f362292747697d0de4ea09e22d9bfc1bca4a38dca7aa9c5defa702218c6c5179597306ab34a309e027c8a33487dc865ad01eed34e4aa1faa24c42d636d9bf018e33afeb62470086d14df23a4dea1c612175c2256c59a2baddfbf8443501594f5944500ae0ff7b3914755e1e6365932c6e8f57e548e48f736356844370aa541d98eaf2fc2023fa980239aa5b7bae986d598ffb189a63669d11467c1fc6f55731e4f6d70c0faab11a1483cecd4174dc6cf6664c0e6b70b575dba8c56374c6918c5028fda154c9966a13abb519cb7893d9523d34d4cb8560832b88e690a5fd765b5569884d9b5b4ec813095ce6232a3f56d28eed7332e973b6594d5e9cf35cfa2135a8046ba1fbdc2ae8bb767bbef107f2cb0dbeeda4fc1c1a4721222ffb8f7a7caeea0e25f2efa36a98f20e8e64ca17640d31a9f9a07e425a04427f9b0a9398a36691ccf6772abac7a654d0f029f40480839d74d8a02014848ca370eac62e3a98c79b31cfecd04661727e17c42b339f13cbd26ba7f296a < (2:ℕ)^5000 ∧ AdjoinRoot.mk (penta 5000 17 15 7) (poly 0xc887ed8260e54fe056b17aab90ec580b212890b413d181c893a2615af35ad7e7893c4ca520bc714bf3012b48dd858316e6b893dd9f1857756e420355fed717323b0d1cd9592b0467eee6a070fc10e5d7d1255d6848b28090b47e677ff1d2a88187c04718195a1328abc6cd511ce41dbe03833d6e951a29ef29e8aff54c16457745c2626801b0b9fcf7bfe9da30cce4dc6d522bef3afd0d4c4cd1819abf9f100866ecf9408fd8b4f7bc2a8b6fa6e837f9e55d4b2092f255ee53852e0a23da8ad1f08bec8cd5e163a3f2f3a7b4c7a43fd85c755dcb697afdf5ead08f4c88975ae58374873ddfb1e074f2c6de5724a4f2c6e75de2981a18fc15026c80f362292747697d0de4ea09e22d9bfc1bca4a38dca7aa9c5defa702218c6c5179597306ab34a309e027c8a33487dc865ad01eed34e4aa1faa24c42d636d9bf018e33afeb62470086d14df23a4dea1c612175c2256c59a2baddfbf8443501594f5944500ae0ff7b3914755e1e6365932c6e8f57e548e48f736356844370aa541d98eaf2fc2023fa980239aa5b7bae986d598ffb189a63669d11467c1fc6f55731e4f6d70c0faab11a1483cecd4174dc6cf6664c0e6b70b575dba8c56374c6918c5028fda154c9966a13abb519cb7893d9523d34d4cb8560832b88e690a5fd765b5569884d9b5b4ec813095ce6232a3f56d28eed7332e973b6594d5e9cf35cfa2135a8046ba1fbdc2ae8bb767bbef107f2cb0dbeeda4fc1c1a4721222ffb8f7a7caeea0e25f2efa36a98f20e8e64ca17640d31a9f9a07e425a04427f9b0a9398a36691ccf6772abac7a654d0f029f40480839d74d8a02014848ca370eac62e3a98c79b31cfecd04661727e17c42b339f13cbd26ba7f296a) =
      AdjoinRoot.mk (penta 5000 17 15 7) X ^ (2^(1000:ℕ)) :=
  checkedCheckpointWord (previous := 0) (j := 1000) (z := 0x2) Twofold.benchmark_dilation_bit benchmark_dilation_bit
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rw [poly_two, pow_zero, pow_one]) trace1000.property

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def trace2500 : {_u : Unit // mixedTraceFrom Twofold.dil2_8192 dil4_8192
    5000 17 15 7 (2500 - 1000) 0xc887ed8260e54fe056b17aab90ec580b212890b413d181c893a2615af35ad7e7893c4ca520bc714bf3012b48dd858316e6b893dd9f1857756e420355fed717323b0d1cd9592b0467eee6a070fc10e5d7d1255d6848b28090b47e677ff1d2a88187c04718195a1328abc6cd511ce41dbe03833d6e951a29ef29e8aff54c16457745c2626801b0b9fcf7bfe9da30cce4dc6d522bef3afd0d4c4cd1819abf9f100866ecf9408fd8b4f7bc2a8b6fa6e837f9e55d4b2092f255ee53852e0a23da8ad1f08bec8cd5e163a3f2f3a7b4c7a43fd85c755dcb697afdf5ead08f4c88975ae58374873ddfb1e074f2c6de5724a4f2c6e75de2981a18fc15026c80f362292747697d0de4ea09e22d9bfc1bca4a38dca7aa9c5defa702218c6c5179597306ab34a309e027c8a33487dc865ad01eed34e4aa1faa24c42d636d9bf018e33afeb62470086d14df23a4dea1c612175c2256c59a2baddfbf8443501594f5944500ae0ff7b3914755e1e6365932c6e8f57e548e48f736356844370aa541d98eaf2fc2023fa980239aa5b7bae986d598ffb189a63669d11467c1fc6f55731e4f6d70c0faab11a1483cecd4174dc6cf6664c0e6b70b575dba8c56374c6918c5028fda154c9966a13abb519cb7893d9523d34d4cb8560832b88e690a5fd765b5569884d9b5b4ec813095ce6232a3f56d28eed7332e973b6594d5e9cf35cfa2135a8046ba1fbdc2ae8bb767bbef107f2cb0dbeeda4fc1c1a4721222ffb8f7a7caeea0e25f2efa36a98f20e8e64ca17640d31a9f9a07e425a04427f9b0a9398a36691ccf6772abac7a654d0f029f40480839d74d8a02014848ca370eac62e3a98c79b31cfecd04661727e17c42b339f13cbd26ba7f296a = 0xb9951bc159bf38a8501b1a4eccb6fadd11173ad9edefe3913117f3c955ad3ea24c46f5995357cbe9c6bba20463adcd9d19f3c84aa42c408c9863f095102a9aa3c71494dcec9660207baca0ed13739b980e23f23061b41ca73de09ee3685f09d5ff0284f9e02ee582f5535816568539aa5755bd45be5b944e8af61ec381db9e65c16f6cd9aeadb714f2a0a24abaf6f753e868ae28a13ded0cf98d4d4b7b3fac64c62fac39cf1ca036319e3dadd567d06d70fb0fb35617da8209752f009616e04f64635fc557d5f12b323a0bb7ab4c4c62be52599b78ae90923b28f002de79a1390700a890b1e0b5bd5e92be0ab71e86b70a91c8980fb080a6a39a31ddf53d4a75cdd595654ff3d33d4aeed152709c893168750580b8532e406b1c3b5516b075f4001756e810f381bd1ae21a33aedcef240da6afd3b7f6e417d6a388243d06351397c0358d1d73e94449b3efc7e90f268afd9ebd2c41b2d4cba1975c05b7058725d068695f77699d9ecde569301db47cd18900f28be149a420a562cee8d1455c9517f942f4c797a226f8d23db07bf4bed69fde7dd82b94d3f4be8d384d4914a5e43630f7de8b0a7de9fded5f3927421832fa783570572f4be5e8a03d0004449e431ab103cd2bc72b0f23117e9fa1d6f262988c7c305175af8e6b529b3d8b03f2a7beb1e499c3060ee3d99941310d467e15c3725edd0eddc34182cc9457e7cd8440bbc23a01ba30f4ac75a9b118fa0e687e8731c931bdb4ef1ab36d809ff1f28d4c80f5f768a19c8af0c84b10c39a0d786566bc0ae9cc4a3c48dcc670618606ec442612955a8f0a3c7ce70c348ddbc7d1d5d1ec4b1a3c3d551ac0cd8afcaa989b5a8bb60e383151cf9337e6874c2d5fe11def} :=
  ⟨(), by decide +kernel⟩

def checkpoint5000_2500R : Nat := 0xb9951bc159bf38a8501b1a4eccb6fadd11173ad9edefe3913117f3c955ad3ea24c46f5995357cbe9c6bba20463adcd9d19f3c84aa42c408c9863f095102a9aa3c71494dcec9660207baca0ed13739b980e23f23061b41ca73de09ee3685f09d5ff0284f9e02ee582f5535816568539aa5755bd45be5b944e8af61ec381db9e65c16f6cd9aeadb714f2a0a24abaf6f753e868ae28a13ded0cf98d4d4b7b3fac64c62fac39cf1ca036319e3dadd567d06d70fb0fb35617da8209752f009616e04f64635fc557d5f12b323a0bb7ab4c4c62be52599b78ae90923b28f002de79a1390700a890b1e0b5bd5e92be0ab71e86b70a91c8980fb080a6a39a31ddf53d4a75cdd595654ff3d33d4aeed152709c893168750580b8532e406b1c3b5516b075f4001756e810f381bd1ae21a33aedcef240da6afd3b7f6e417d6a388243d06351397c0358d1d73e94449b3efc7e90f268afd9ebd2c41b2d4cba1975c05b7058725d068695f77699d9ecde569301db47cd18900f28be149a420a562cee8d1455c9517f942f4c797a226f8d23db07bf4bed69fde7dd82b94d3f4be8d384d4914a5e43630f7de8b0a7de9fded5f3927421832fa783570572f4be5e8a03d0004449e431ab103cd2bc72b0f23117e9fa1d6f262988c7c305175af8e6b529b3d8b03f2a7beb1e499c3060ee3d99941310d467e15c3725edd0eddc34182cc9457e7cd8440bbc23a01ba30f4ac75a9b118fa0e687e8731c931bdb4ef1ab36d809ff1f28d4c80f5f768a19c8af0c84b10c39a0d786566bc0ae9cc4a3c48dcc670618606ec442612955a8f0a3c7ce70c348ddbc7d1d5d1ec4b1a3c3d551ac0cd8afcaa989b5a8bb60e383151cf9337e6874c2d5fe11def ^^^ 2
def checkpoint5000_2500S : Nat := 0x4052118144e050ad81c89ad4407868f049c38aabdba1ba6834936aeb38b4ce50cffdd621de59717a8ed6ed8aa94055d54fe999c5bb6d801f59fdb959205f9527a50ebcb6b511e333fb21faca3962659f907d25a32ab7b36d6b94c877a7019c8fbbbf31e73c3e4cac966f0df6ca3e2ff9b1edb13516569d99559907629790f095728b3354f9d93b9d275e5e31f08a7f623d3e94cb2340c774963a8b6ac37e981084f5e9db231ea8b01bd701ba617fb1b51e7f025d77b0d02ae1fe8aaa8e53f12be2f9566ff7457260b8a81198f3a9ed390608fcc99f4b3934349b449fa719779b2a59f2d1a06d683fbc46d116b21379a007f8fbc552903defb5ee14e33f7f82bfe1510061b8c3d51b41b8222324bd1ed046bdb5d330670fd5405d34b404bab0d090598423e78018fb56305bdf763fcb9b65a9e53d2c360fedd399ecc47d31518b33558bf112ebd0923b3d024cb17bb8a2425aae04e6f9f2bdcb1d583b00b5af177569d53794b189d4ddcfa15a94c3705a2846f40bae443d7b00919227b09fcdee42398af1fbb89a98176731c917ca906607bf9be830a4b2c65f47b0abc299e1ea67bde75baa9ae6a69e91cb5fd647a7a502cfa55a979a9f988e043d923793391399360dcabcf9e8095d132ba1a012d0b5601f78217218ff518e14964ae7bad7feca48870307fc79235da4f3f2eb35f6564bacdc5e27b4a3a756f6de3d27be8eeb0b74ca4aeffab68ac3dfdf175e12dbf23ed7509a44287327c788a534d336cab49b20994c1e89c6113b1ec690f29beb07e4feb8b2558d96972b474fec943746c7135d49dbc9ed8171c64aa75e09974645a03a48a4b579198c7ddfae736895be4e561f32ca9ba1cb0a837634ca686a514375
def checkpoint5000_2500T : Nat := 0xb073fa253ba3e68758d9d2f41c4c37e621e8f7ed2865b2680a4bfbceebb20d45607b865c4ac390317ec05d1e04122c7b1b214561e8b4cf4014d9c00e7dc9acde5868addcd741f217de41919f18bad37df1a06880025ce2644124fed9160fe322153456611d167cf3eee00f6b074cd4a8ab7212366f2e190cef12c40d0479128d573e62b2db38cf4bf45f3c84d88780b353ad3eb23f169cd3d5f0dada310e6d55d094c458665e1fe33fd60494332a0e2599841da198884dc5b32df5b92c19a9e0c155f34b0be41627ee8fe937526f9f954ee8fd18d348457701eef501e66d8eb7e4864b4bb3c04f91bb3abe9943e94d3da52213eb2b05f75553ebe59f415083a658e0151f0ba2ef3e0942643293b9ee8dfb15bbb38208cc2bfb99625f00dd0e46e78f353d7c528fb0df00740a4035f05003ebce2fbb7458fd22a3825de568f9e272212f5944bb6ce58d100fd4458df10d21f6feb3ba95bd28f48f569b0da25e4d0c3bdc025ee2e3e50bc4fe23fdde721524e8567f1543e2fbd76055e83997611511c3b7a78f020714c434998f9eea068a38d158bf85590279fd275d892ec9e84983407202f5520d09e2880d2416ba09ce98d102db2f85201ff83d1f95cf1b48298bb81b325974b9ed9a3e4bf15b475c4195cdb343157e0b46b429da564622c6918f4e25f3f7b39d86e9596ba9aa7075dd3c2083cb8c2c93f482689d4a87da56ba3a4f8220f42c7526d78338e3625bd1bb2a1e784061af7cebc58119f440dee497b979844af46e9fcde0c3677eafb562a7287a65de9b10a8161e588fb12480490da7f92a9f99d79c742226b0b7bd4af130c10db5f50517303fc2445dbbd40a3e5bba22d5da82e4ca2c859b67fc3b46f4b944
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private def checkpoint5000_2500Cert : {_u : Unit // bezoutValue 1250 5000 17 15 7 checkpoint5000_2500R checkpoint5000_2500S checkpoint5000_2500T = 1} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 50000 in
theorem checkpoint5000_2500Coprime : IsCoprime (penta 5000 17 15 7) (poly checkpoint5000_2500R) :=
  bezout_coprime (fuel := 1250) (s := checkpoint5000_2500S) (t := checkpoint5000_2500T)
    (by decide +kernel) checkpoint5000_2500Cert.property

set_option maxRecDepth 50000 in
private theorem trace2500_sound :
    0xb9951bc159bf38a8501b1a4eccb6fadd11173ad9edefe3913117f3c955ad3ea24c46f5995357cbe9c6bba20463adcd9d19f3c84aa42c408c9863f095102a9aa3c71494dcec9660207baca0ed13739b980e23f23061b41ca73de09ee3685f09d5ff0284f9e02ee582f5535816568539aa5755bd45be5b944e8af61ec381db9e65c16f6cd9aeadb714f2a0a24abaf6f753e868ae28a13ded0cf98d4d4b7b3fac64c62fac39cf1ca036319e3dadd567d06d70fb0fb35617da8209752f009616e04f64635fc557d5f12b323a0bb7ab4c4c62be52599b78ae90923b28f002de79a1390700a890b1e0b5bd5e92be0ab71e86b70a91c8980fb080a6a39a31ddf53d4a75cdd595654ff3d33d4aeed152709c893168750580b8532e406b1c3b5516b075f4001756e810f381bd1ae21a33aedcef240da6afd3b7f6e417d6a388243d06351397c0358d1d73e94449b3efc7e90f268afd9ebd2c41b2d4cba1975c05b7058725d068695f77699d9ecde569301db47cd18900f28be149a420a562cee8d1455c9517f942f4c797a226f8d23db07bf4bed69fde7dd82b94d3f4be8d384d4914a5e43630f7de8b0a7de9fded5f3927421832fa783570572f4be5e8a03d0004449e431ab103cd2bc72b0f23117e9fa1d6f262988c7c305175af8e6b529b3d8b03f2a7beb1e499c3060ee3d99941310d467e15c3725edd0eddc34182cc9457e7cd8440bbc23a01ba30f4ac75a9b118fa0e687e8731c931bdb4ef1ab36d809ff1f28d4c80f5f768a19c8af0c84b10c39a0d786566bc0ae9cc4a3c48dcc670618606ec442612955a8f0a3c7ce70c348ddbc7d1d5d1ec4b1a3c3d551ac0cd8afcaa989b5a8bb60e383151cf9337e6874c2d5fe11def < (2:ℕ)^5000 ∧ AdjoinRoot.mk (penta 5000 17 15 7) (poly 0xb9951bc159bf38a8501b1a4eccb6fadd11173ad9edefe3913117f3c955ad3ea24c46f5995357cbe9c6bba20463adcd9d19f3c84aa42c408c9863f095102a9aa3c71494dcec9660207baca0ed13739b980e23f23061b41ca73de09ee3685f09d5ff0284f9e02ee582f5535816568539aa5755bd45be5b944e8af61ec381db9e65c16f6cd9aeadb714f2a0a24abaf6f753e868ae28a13ded0cf98d4d4b7b3fac64c62fac39cf1ca036319e3dadd567d06d70fb0fb35617da8209752f009616e04f64635fc557d5f12b323a0bb7ab4c4c62be52599b78ae90923b28f002de79a1390700a890b1e0b5bd5e92be0ab71e86b70a91c8980fb080a6a39a31ddf53d4a75cdd595654ff3d33d4aeed152709c893168750580b8532e406b1c3b5516b075f4001756e810f381bd1ae21a33aedcef240da6afd3b7f6e417d6a388243d06351397c0358d1d73e94449b3efc7e90f268afd9ebd2c41b2d4cba1975c05b7058725d068695f77699d9ecde569301db47cd18900f28be149a420a562cee8d1455c9517f942f4c797a226f8d23db07bf4bed69fde7dd82b94d3f4be8d384d4914a5e43630f7de8b0a7de9fded5f3927421832fa783570572f4be5e8a03d0004449e431ab103cd2bc72b0f23117e9fa1d6f262988c7c305175af8e6b529b3d8b03f2a7beb1e499c3060ee3d99941310d467e15c3725edd0eddc34182cc9457e7cd8440bbc23a01ba30f4ac75a9b118fa0e687e8731c931bdb4ef1ab36d809ff1f28d4c80f5f768a19c8af0c84b10c39a0d786566bc0ae9cc4a3c48dcc670618606ec442612955a8f0a3c7ce70c348ddbc7d1d5d1ec4b1a3c3d551ac0cd8afcaa989b5a8bb60e383151cf9337e6874c2d5fe11def) =
      AdjoinRoot.mk (penta 5000 17 15 7) X ^ (2^(2500:ℕ)) :=
  checkedCheckpointWord (previous := 1000) (j := 2500) (z := 0xc887ed8260e54fe056b17aab90ec580b212890b413d181c893a2615af35ad7e7893c4ca520bc714bf3012b48dd858316e6b893dd9f1857756e420355fed717323b0d1cd9592b0467eee6a070fc10e5d7d1255d6848b28090b47e677ff1d2a88187c04718195a1328abc6cd511ce41dbe03833d6e951a29ef29e8aff54c16457745c2626801b0b9fcf7bfe9da30cce4dc6d522bef3afd0d4c4cd1819abf9f100866ecf9408fd8b4f7bc2a8b6fa6e837f9e55d4b2092f255ee53852e0a23da8ad1f08bec8cd5e163a3f2f3a7b4c7a43fd85c755dcb697afdf5ead08f4c88975ae58374873ddfb1e074f2c6de5724a4f2c6e75de2981a18fc15026c80f362292747697d0de4ea09e22d9bfc1bca4a38dca7aa9c5defa702218c6c5179597306ab34a309e027c8a33487dc865ad01eed34e4aa1faa24c42d636d9bf018e33afeb62470086d14df23a4dea1c612175c2256c59a2baddfbf8443501594f5944500ae0ff7b3914755e1e6365932c6e8f57e548e48f736356844370aa541d98eaf2fc2023fa980239aa5b7bae986d598ffb189a63669d11467c1fc6f55731e4f6d70c0faab11a1483cecd4174dc6cf6664c0e6b70b575dba8c56374c6918c5028fda154c9966a13abb519cb7893d9523d34d4cb8560832b88e690a5fd765b5569884d9b5b4ec813095ce6232a3f56d28eed7332e973b6594d5e9cf35cfa2135a8046ba1fbdc2ae8bb767bbef107f2cb0dbeeda4fc1c1a4721222ffb8f7a7caeea0e25f2efa36a98f20e8e64ca17640d31a9f9a07e425a04427f9b0a9398a36691ccf6772abac7a654d0f029f40480839d74d8a02014848ca370eac62e3a98c79b31cfecd04661727e17c42b339f13cbd26ba7f296a) Twofold.benchmark_dilation_bit benchmark_dilation_bit
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    trace1000_sound.1 trace1000_sound.2 trace2500.property

private theorem schedule5000 : checkpointSchedule 5000 = [1000, 2500] := by decide +kernel

set_option maxRecDepth 50000 in
theorem degree5000_checkpoints :
    ∀ q : ℕ, q.Prime → q ∣ 5000 →
      IsCoprime (X^5000 + X^17 + X^15 + X^7 + 1 : (ZMod 2)[X]) (X^(2^((5000:ℕ)/q)) - X) := by
  intro q hq hdiv
  change IsCoprime (penta 5000 17 15 7) (X^(2^((5000:ℕ)/q)) - X)
  have h := checkpointSchedule_has_prime (by decide : (5000:ℕ) ≠ 0) hq hdiv
  simp only [schedule5000, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · rw [h]
    exact coprime_from_checkpoint_word trace1000_sound.2 checkpoint5000_1000Coprime
  · rw [h]
    exact coprime_from_checkpoint_word trace2500_sound.2 checkpoint5000_2500Coprime

open OMA.R_oeis_a344146_R1_H1_R1 (packedWitness)

private noncomputable def packedRow5000 : ℕ × ℕ × ℕ :=
  let row := packedWitness.choose >>> (18*(5000-4))
  (row % 64, (row >>> 6) % 64, (row >>> 12) % 64)

set_option maxRecDepth 80000 in
private theorem packedRow5000_eq : packedRow5000 = (17, 15, 7) := by
  let unpack : ℕ → ℕ × ℕ × ℕ := fun bits =>
    let row := bits >>> (18*(5000-4))
    (row % 64, (row >>> 6) % 64, (row >>> 12) % 64)
  change unpack packedWitness.choose = _
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
theorem degree5000_H2 :
    let bits := packedWitness.choose
    let row := bits >>> (18*((5000:ℕ)-4))
    let a := row % 64
    let b := (row >>> 6) % 64
    let c := (row >>> 12) % 64
    let f := (X^5000 + X^a + X^b + X^c + 1 : (ZMod 2)[X])
    ∀ q : ℕ, q.Prime → q ∣ 5000 → IsCoprime f (X^(2^((5000:ℕ)/q)) - X) := by
  dsimp only
  have ha := congrArg (fun p : ℕ × ℕ × ℕ => p.1) packedRow5000_eq
  have hb := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) packedRow5000_eq
  have hc := congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) packedRow5000_eq
  dsimp only [packedRow5000] at ha hb hc
  simpa only [ha, hb, hc] using degree5000_checkpoints

end A344146H2BezoutRow5000

theorem OMA.solution : OMA.R_oeis_a344146_R1_H1_R1_H2_R1.H1 := by
  exact A344146H2BezoutRow5000.degree5000_H2
