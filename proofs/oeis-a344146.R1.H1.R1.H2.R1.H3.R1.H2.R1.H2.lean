import OMAReductions.R_oeis_a344146_R1_H1_R1_H2_R1_H3_R1_H2_R1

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




private def mask2_4096_2048 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def mask2_4096_1024 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def mask2_4096_512 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def mask2_4096_256 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def mask2_4096_128 : ℕ := 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff
private def mask2_4096_64 : ℕ := 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff
private def mask2_4096_32 : ℕ := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff
private def mask2_4096_16 : ℕ := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
private def mask2_4096_8 : ℕ := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
private def mask2_4096_4 : ℕ := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
private def mask2_4096_2 : ℕ := 0x33333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333
private def mask2_4096_1 : ℕ := 0x55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555

private def dil2_4096 (z : ℕ) : ℕ :=
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 2048)) mask2_4096_2048
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 1024)) mask2_4096_1024
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 512)) mask2_4096_512
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 256)) mask2_4096_256
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 128)) mask2_4096_128
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 64)) mask2_4096_64
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 32)) mask2_4096_32
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 16)) mask2_4096_16
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 8)) mask2_4096_8
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 4)) mask2_4096_4
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 2)) mask2_4096_2
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 1)) mask2_4096_1
  z

private def staticMasks2_4096 : List (ℕ × ℕ) := [(2048, mask2_4096_2048), (1024, mask2_4096_1024), (512, mask2_4096_512), (256, mask2_4096_256), (128, mask2_4096_128), (64, mask2_4096_64), (32, mask2_4096_32), (16, mask2_4096_16), (8, mask2_4096_8), (4, mask2_4096_4), (2, mask2_4096_2), (1, mask2_4096_1)]

private theorem staticMasks2_4096_eq : stages 0 12 = staticMasks2_4096 := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem dil2_4096_eq (z : ℕ) : dil2_4096 z = spread 12 z := by
  unfold spread
  rw [staticMasks2_4096_eq]
  rfl

theorem dil2_4096_bit (z : ℕ) (hz : z < 2 ^ (4096 : ℕ)) (i : ℕ) :
    (dil2_4096 z).testBit i = (decide (2 ∣ i) && z.testBit (i / 2)) := by
  rw [dil2_4096_eq]
  apply spread_testBit 12 z _ i
  have hw : (2 : ℕ)^12 = 4096 := by decide
  simpa only [hw] using hz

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



private def mask4_4096_6144 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def mask4_4096_3072 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def mask4_4096_1536 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def mask4_4096_768 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def mask4_4096_384 : ℕ := 0xffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff
private def mask4_4096_192 : ℕ := 0xffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff
private def mask4_4096_96 : ℕ := 0xffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff
private def mask4_4096_48 : ℕ := 0xffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff
private def mask4_4096_24 : ℕ := 0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff
private def mask4_4096_12 : ℕ := 0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f
private def mask4_4096_6 : ℕ := 0x303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303
private def mask4_4096_3 : ℕ := 0x1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111

private def dil4_4096 (z : ℕ) : ℕ :=
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 6144)) mask4_4096_6144
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 3072)) mask4_4096_3072
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 1536)) mask4_4096_1536
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 768)) mask4_4096_768
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 384)) mask4_4096_384
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 192)) mask4_4096_192
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 96)) mask4_4096_96
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 48)) mask4_4096_48
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 24)) mask4_4096_24
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 12)) mask4_4096_12
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 6)) mask4_4096_6
  let z := Nat.land (Nat.lor z (Nat.shiftLeft z 3)) mask4_4096_3
  z

private def staticMasks4_4096 : List (ℕ × ℕ) := [(6144, mask4_4096_6144), (3072, mask4_4096_3072), (1536, mask4_4096_1536), (768, mask4_4096_768), (384, mask4_4096_384), (192, mask4_4096_192), (96, mask4_4096_96), (48, mask4_4096_48), (24, mask4_4096_24), (12, mask4_4096_12), (6, mask4_4096_6), (3, mask4_4096_3)]

private theorem staticMasks4_4096_eq : stages 0 12 = staticMasks4_4096 := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem dil4_4096_eq (z : ℕ) : dil4_4096 z = spread 12 z := by
  unfold spread
  rw [staticMasks4_4096_eq]
  rfl

theorem dil4_4096_bit (z : ℕ) (hz : z < 2 ^ (4096 : ℕ)) (i : ℕ) :
    (dil4_4096 z).testBit i = (decide (4 ∣ i) && z.testBit (i / 4)) := by
  rw [dil4_4096_eq]
  apply spread_testBit 12 z _ i
  have hw : (2 : ℕ)^12 = 4096 := by decide
  simpa only [hw] using hz

open OMA.R_oeis_a344146_R1_H1_R1 (packedWitness)

private def selectedSchedule (n : ℕ) : List ℕ :=
  ((n.primeFactorsList.eraseDups.reverse).filter fun q =>
    decide (2 < q ∧ q < n ∧ 8 < n/q)).map (n / ·)

private theorem selected_schedule_member {n q : ℕ} (hn : n ≠ 0)
    (hodd : 2 < q) (hproper : q < n) (hprime : q.Prime) (hdiv : q ∣ n) (hlong : 8 < n/q) :
    n / q ∈ selectedSchedule n := by
  unfold selectedSchedule
  exact List.mem_map.mpr ⟨q, List.mem_filter.mpr
    ⟨List.mem_reverse.mpr (List.mem_eraseDups.mpr ((Nat.mem_primeFactorsList_iff_dvd hn hprime).mpr hdiv)),
      decide_eq_true ⟨hodd, hproper, hlong⟩⟩, rfl⟩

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
private def c3202 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3202
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3210 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3210
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3218 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3218
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3226 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3226
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3234 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3234
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3242 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3242
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3250 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3250
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3258 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3258
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3266 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3266
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3274 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3274
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3282 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3282
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3290 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3290
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3298 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3298
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3306 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3306
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3314 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3314
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3322 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3322
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3330 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3330
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3338 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3338
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3346 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3346
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3354 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3354
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3362 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3362
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3370 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3370
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3378 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3378
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3386 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3386
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3394 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3394
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3402 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3402
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3410 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3410
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3418 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3418
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3426 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3426
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3434 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3434
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3442 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3442
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3450 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3450
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3458 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3458
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3466 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3466
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3474 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3474
      6 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3480 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3480
      7 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3487 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3487
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3495 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3495
      7 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3502 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3502
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3510 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3510
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3518 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3518
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3526 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3526
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3534 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3534
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3542 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3542
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3550 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3550
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3558 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3558
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3566 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3566
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3574 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3574
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3582 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3582
      7 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3589 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3589
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3597 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3597
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3605 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3605
      7 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3612 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3612
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3620 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3620
      7 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3627 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3627
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3635 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3635
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3643 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3643
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3651 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3651
      6 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3657 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3657
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3665 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3665
      7 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3672 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3672
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3680 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3680
      6 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3686 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3686
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3694 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3694
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3702 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3702
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3710 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3710
      7 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3717 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3717
      7 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3724 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3724
      7 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3731 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3731
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3739 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3739
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3747 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3747
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3755 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3755
      7 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3762 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3762
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3770 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3770
      5 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3775 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3775
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3783 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3783
      7 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3790 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3790
      6 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3796 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3796
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3804 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3804
      6 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3810 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3810
      6 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3816 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3816
      6 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3822 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3822
      7 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3829 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3829
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3837 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3837
      6 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3843 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3843
      7 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3850 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3850
      7 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3857 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3857
      7 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3864 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3864
      7 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3871 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3871
      7 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3878 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3878
      7 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3885 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3885
      6 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3891 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3891
      6 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3897 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3897
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3905 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3905
      7 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3912 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3912
      6 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3918 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3918
      7 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3925 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3925
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3933 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3933
      5 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3938 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3938
      6 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3944 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3944
      7 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3951 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3951
      6 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3957 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3957
      6 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3963 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3963
      7 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3970 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3970
      6 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3976 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3976
      5 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3981 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3981
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3989 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3989
      7 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3996 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3996
      6 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4002 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 4002
      6 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4008 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 4008
      4 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

private theorem joinChecks {lo mid hi : ℕ}
    (hl : ∀ n, lo ≤ n → n < mid → checkSelectedRow Twofold.dil2_4096 dil4_4096 packedWitness.choose n = true)
    (hr : ∀ n, mid ≤ n → n < hi → checkSelectedRow Twofold.dil2_4096 dil4_4096 packedWitness.choose n = true)
    (n : ℕ) (hlo : lo ≤ n) (hhi : n < hi) :
    checkSelectedRow Twofold.dil2_4096 dil4_4096 packedWitness.choose n = true := by
  by_cases h : n < mid
  · exact hl n hlo h
  · exact hr n (by omega) hhi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem verifiedRows :
    ∀ n, 3202 ≤ n → n < 4012 →
      checkSelectedRow Twofold.dil2_4096 dil4_4096 packedWitness.choose n = true :=
  (joinChecks (lo := 3202) (mid := 3635) (hi := 4012)
  (joinChecks (lo := 3202) (mid := 3418) (hi := 3635)
  (joinChecks (lo := 3202) (mid := 3306) (hi := 3418)
  (joinChecks (lo := 3202) (mid := 3250) (hi := 3306)
  (joinChecks (lo := 3202) (mid := 3226) (hi := 3250)
  (joinChecks (lo := 3202) (mid := 3210) (hi := 3226)
  (fun n hlo hhi => selectedBlock_at c3202.property hlo hhi)
  (joinChecks (lo := 3210) (mid := 3218) (hi := 3226)
  (fun n hlo hhi => selectedBlock_at c3210.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3218.property hlo hhi)))
  (joinChecks (lo := 3226) (mid := 3234) (hi := 3250)
  (fun n hlo hhi => selectedBlock_at c3226.property hlo hhi)
  (joinChecks (lo := 3234) (mid := 3242) (hi := 3250)
  (fun n hlo hhi => selectedBlock_at c3234.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3242.property hlo hhi))))
  (joinChecks (lo := 3250) (mid := 3274) (hi := 3306)
  (joinChecks (lo := 3250) (mid := 3258) (hi := 3274)
  (fun n hlo hhi => selectedBlock_at c3250.property hlo hhi)
  (joinChecks (lo := 3258) (mid := 3266) (hi := 3274)
  (fun n hlo hhi => selectedBlock_at c3258.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3266.property hlo hhi)))
  (joinChecks (lo := 3274) (mid := 3290) (hi := 3306)
  (joinChecks (lo := 3274) (mid := 3282) (hi := 3290)
  (fun n hlo hhi => selectedBlock_at c3274.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3282.property hlo hhi))
  (joinChecks (lo := 3290) (mid := 3298) (hi := 3306)
  (fun n hlo hhi => selectedBlock_at c3290.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3298.property hlo hhi)))))
  (joinChecks (lo := 3306) (mid := 3362) (hi := 3418)
  (joinChecks (lo := 3306) (mid := 3330) (hi := 3362)
  (joinChecks (lo := 3306) (mid := 3314) (hi := 3330)
  (fun n hlo hhi => selectedBlock_at c3306.property hlo hhi)
  (joinChecks (lo := 3314) (mid := 3322) (hi := 3330)
  (fun n hlo hhi => selectedBlock_at c3314.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3322.property hlo hhi)))
  (joinChecks (lo := 3330) (mid := 3346) (hi := 3362)
  (joinChecks (lo := 3330) (mid := 3338) (hi := 3346)
  (fun n hlo hhi => selectedBlock_at c3330.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3338.property hlo hhi))
  (joinChecks (lo := 3346) (mid := 3354) (hi := 3362)
  (fun n hlo hhi => selectedBlock_at c3346.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3354.property hlo hhi))))
  (joinChecks (lo := 3362) (mid := 3386) (hi := 3418)
  (joinChecks (lo := 3362) (mid := 3370) (hi := 3386)
  (fun n hlo hhi => selectedBlock_at c3362.property hlo hhi)
  (joinChecks (lo := 3370) (mid := 3378) (hi := 3386)
  (fun n hlo hhi => selectedBlock_at c3370.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3378.property hlo hhi)))
  (joinChecks (lo := 3386) (mid := 3402) (hi := 3418)
  (joinChecks (lo := 3386) (mid := 3394) (hi := 3402)
  (fun n hlo hhi => selectedBlock_at c3386.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3394.property hlo hhi))
  (joinChecks (lo := 3402) (mid := 3410) (hi := 3418)
  (fun n hlo hhi => selectedBlock_at c3402.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3410.property hlo hhi))))))
  (joinChecks (lo := 3418) (mid := 3526) (hi := 3635)
  (joinChecks (lo := 3418) (mid := 3474) (hi := 3526)
  (joinChecks (lo := 3418) (mid := 3442) (hi := 3474)
  (joinChecks (lo := 3418) (mid := 3426) (hi := 3442)
  (fun n hlo hhi => selectedBlock_at c3418.property hlo hhi)
  (joinChecks (lo := 3426) (mid := 3434) (hi := 3442)
  (fun n hlo hhi => selectedBlock_at c3426.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3434.property hlo hhi)))
  (joinChecks (lo := 3442) (mid := 3458) (hi := 3474)
  (joinChecks (lo := 3442) (mid := 3450) (hi := 3458)
  (fun n hlo hhi => selectedBlock_at c3442.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3450.property hlo hhi))
  (joinChecks (lo := 3458) (mid := 3466) (hi := 3474)
  (fun n hlo hhi => selectedBlock_at c3458.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3466.property hlo hhi))))
  (joinChecks (lo := 3474) (mid := 3495) (hi := 3526)
  (joinChecks (lo := 3474) (mid := 3480) (hi := 3495)
  (fun n hlo hhi => selectedBlock_at c3474.property hlo hhi)
  (joinChecks (lo := 3480) (mid := 3487) (hi := 3495)
  (fun n hlo hhi => selectedBlock_at c3480.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3487.property hlo hhi)))
  (joinChecks (lo := 3495) (mid := 3510) (hi := 3526)
  (joinChecks (lo := 3495) (mid := 3502) (hi := 3510)
  (fun n hlo hhi => selectedBlock_at c3495.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3502.property hlo hhi))
  (joinChecks (lo := 3510) (mid := 3518) (hi := 3526)
  (fun n hlo hhi => selectedBlock_at c3510.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3518.property hlo hhi)))))
  (joinChecks (lo := 3526) (mid := 3582) (hi := 3635)
  (joinChecks (lo := 3526) (mid := 3550) (hi := 3582)
  (joinChecks (lo := 3526) (mid := 3534) (hi := 3550)
  (fun n hlo hhi => selectedBlock_at c3526.property hlo hhi)
  (joinChecks (lo := 3534) (mid := 3542) (hi := 3550)
  (fun n hlo hhi => selectedBlock_at c3534.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3542.property hlo hhi)))
  (joinChecks (lo := 3550) (mid := 3566) (hi := 3582)
  (joinChecks (lo := 3550) (mid := 3558) (hi := 3566)
  (fun n hlo hhi => selectedBlock_at c3550.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3558.property hlo hhi))
  (joinChecks (lo := 3566) (mid := 3574) (hi := 3582)
  (fun n hlo hhi => selectedBlock_at c3566.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3574.property hlo hhi))))
  (joinChecks (lo := 3582) (mid := 3605) (hi := 3635)
  (joinChecks (lo := 3582) (mid := 3589) (hi := 3605)
  (fun n hlo hhi => selectedBlock_at c3582.property hlo hhi)
  (joinChecks (lo := 3589) (mid := 3597) (hi := 3605)
  (fun n hlo hhi => selectedBlock_at c3589.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3597.property hlo hhi)))
  (joinChecks (lo := 3605) (mid := 3620) (hi := 3635)
  (joinChecks (lo := 3605) (mid := 3612) (hi := 3620)
  (fun n hlo hhi => selectedBlock_at c3605.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3612.property hlo hhi))
  (joinChecks (lo := 3620) (mid := 3627) (hi := 3635)
  (fun n hlo hhi => selectedBlock_at c3620.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3627.property hlo hhi)))))))
  (joinChecks (lo := 3635) (mid := 3829) (hi := 4012)
  (joinChecks (lo := 3635) (mid := 3731) (hi := 3829)
  (joinChecks (lo := 3635) (mid := 3680) (hi := 3731)
  (joinChecks (lo := 3635) (mid := 3657) (hi := 3680)
  (joinChecks (lo := 3635) (mid := 3643) (hi := 3657)
  (fun n hlo hhi => selectedBlock_at c3635.property hlo hhi)
  (joinChecks (lo := 3643) (mid := 3651) (hi := 3657)
  (fun n hlo hhi => selectedBlock_at c3643.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3651.property hlo hhi)))
  (joinChecks (lo := 3657) (mid := 3665) (hi := 3680)
  (fun n hlo hhi => selectedBlock_at c3657.property hlo hhi)
  (joinChecks (lo := 3665) (mid := 3672) (hi := 3680)
  (fun n hlo hhi => selectedBlock_at c3665.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3672.property hlo hhi))))
  (joinChecks (lo := 3680) (mid := 3702) (hi := 3731)
  (joinChecks (lo := 3680) (mid := 3686) (hi := 3702)
  (fun n hlo hhi => selectedBlock_at c3680.property hlo hhi)
  (joinChecks (lo := 3686) (mid := 3694) (hi := 3702)
  (fun n hlo hhi => selectedBlock_at c3686.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3694.property hlo hhi)))
  (joinChecks (lo := 3702) (mid := 3717) (hi := 3731)
  (joinChecks (lo := 3702) (mid := 3710) (hi := 3717)
  (fun n hlo hhi => selectedBlock_at c3702.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3710.property hlo hhi))
  (joinChecks (lo := 3717) (mid := 3724) (hi := 3731)
  (fun n hlo hhi => selectedBlock_at c3717.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3724.property hlo hhi)))))
  (joinChecks (lo := 3731) (mid := 3783) (hi := 3829)
  (joinChecks (lo := 3731) (mid := 3755) (hi := 3783)
  (joinChecks (lo := 3731) (mid := 3739) (hi := 3755)
  (fun n hlo hhi => selectedBlock_at c3731.property hlo hhi)
  (joinChecks (lo := 3739) (mid := 3747) (hi := 3755)
  (fun n hlo hhi => selectedBlock_at c3739.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3747.property hlo hhi)))
  (joinChecks (lo := 3755) (mid := 3770) (hi := 3783)
  (joinChecks (lo := 3755) (mid := 3762) (hi := 3770)
  (fun n hlo hhi => selectedBlock_at c3755.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3762.property hlo hhi))
  (joinChecks (lo := 3770) (mid := 3775) (hi := 3783)
  (fun n hlo hhi => selectedBlock_at c3770.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3775.property hlo hhi))))
  (joinChecks (lo := 3783) (mid := 3804) (hi := 3829)
  (joinChecks (lo := 3783) (mid := 3790) (hi := 3804)
  (fun n hlo hhi => selectedBlock_at c3783.property hlo hhi)
  (joinChecks (lo := 3790) (mid := 3796) (hi := 3804)
  (fun n hlo hhi => selectedBlock_at c3790.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3796.property hlo hhi)))
  (joinChecks (lo := 3804) (mid := 3816) (hi := 3829)
  (joinChecks (lo := 3804) (mid := 3810) (hi := 3816)
  (fun n hlo hhi => selectedBlock_at c3804.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3810.property hlo hhi))
  (joinChecks (lo := 3816) (mid := 3822) (hi := 3829)
  (fun n hlo hhi => selectedBlock_at c3816.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3822.property hlo hhi))))))
  (joinChecks (lo := 3829) (mid := 3925) (hi := 4012)
  (joinChecks (lo := 3829) (mid := 3878) (hi := 3925)
  (joinChecks (lo := 3829) (mid := 3850) (hi := 3878)
  (joinChecks (lo := 3829) (mid := 3837) (hi := 3850)
  (fun n hlo hhi => selectedBlock_at c3829.property hlo hhi)
  (joinChecks (lo := 3837) (mid := 3843) (hi := 3850)
  (fun n hlo hhi => selectedBlock_at c3837.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3843.property hlo hhi)))
  (joinChecks (lo := 3850) (mid := 3864) (hi := 3878)
  (joinChecks (lo := 3850) (mid := 3857) (hi := 3864)
  (fun n hlo hhi => selectedBlock_at c3850.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3857.property hlo hhi))
  (joinChecks (lo := 3864) (mid := 3871) (hi := 3878)
  (fun n hlo hhi => selectedBlock_at c3864.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3871.property hlo hhi))))
  (joinChecks (lo := 3878) (mid := 3897) (hi := 3925)
  (joinChecks (lo := 3878) (mid := 3885) (hi := 3897)
  (fun n hlo hhi => selectedBlock_at c3878.property hlo hhi)
  (joinChecks (lo := 3885) (mid := 3891) (hi := 3897)
  (fun n hlo hhi => selectedBlock_at c3885.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3891.property hlo hhi)))
  (joinChecks (lo := 3897) (mid := 3912) (hi := 3925)
  (joinChecks (lo := 3897) (mid := 3905) (hi := 3912)
  (fun n hlo hhi => selectedBlock_at c3897.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3905.property hlo hhi))
  (joinChecks (lo := 3912) (mid := 3918) (hi := 3925)
  (fun n hlo hhi => selectedBlock_at c3912.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3918.property hlo hhi)))))
  (joinChecks (lo := 3925) (mid := 3970) (hi := 4012)
  (joinChecks (lo := 3925) (mid := 3944) (hi := 3970)
  (joinChecks (lo := 3925) (mid := 3933) (hi := 3944)
  (fun n hlo hhi => selectedBlock_at c3925.property hlo hhi)
  (joinChecks (lo := 3933) (mid := 3938) (hi := 3944)
  (fun n hlo hhi => selectedBlock_at c3933.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3938.property hlo hhi)))
  (joinChecks (lo := 3944) (mid := 3957) (hi := 3970)
  (joinChecks (lo := 3944) (mid := 3951) (hi := 3957)
  (fun n hlo hhi => selectedBlock_at c3944.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3951.property hlo hhi))
  (joinChecks (lo := 3957) (mid := 3963) (hi := 3970)
  (fun n hlo hhi => selectedBlock_at c3957.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3963.property hlo hhi))))
  (joinChecks (lo := 3970) (mid := 3989) (hi := 4012)
  (joinChecks (lo := 3970) (mid := 3976) (hi := 3989)
  (fun n hlo hhi => selectedBlock_at c3970.property hlo hhi)
  (joinChecks (lo := 3976) (mid := 3981) (hi := 3989)
  (fun n hlo hhi => selectedBlock_at c3976.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3981.property hlo hhi)))
  (joinChecks (lo := 3989) (mid := 4002) (hi := 4012)
  (joinChecks (lo := 3989) (mid := 3996) (hi := 4002)
  (fun n hlo hhi => selectedBlock_at c3989.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3996.property hlo hhi))
  (joinChecks (lo := 4002) (mid := 4008) (hi := 4012)
  (fun n hlo hhi => selectedBlock_at c4002.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4008.property hlo hhi))))))))

end UltraScoutPenta.Coprime

theorem OMA.solution : OMA.R_oeis_a344146_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro n q hlo hhi hodd hproper hprime hdiv hlong
  have hrow := UltraScoutPenta.Coprime.verifiedRows n hlo hhi
  have hmem := UltraScoutPenta.Coprime.selected_schedule_member
    (by omega) hodd hproper hprime hdiv hlong
  exact UltraScoutPenta.Coprime.selectedRow_sound (n := n) (j := n / q)
    UltraScoutPenta.Coprime.Twofold.dil2_4096_bit UltraScoutPenta.Coprime.dil4_4096_bit (by omega) (by omega) (by omega) hrow hmem
