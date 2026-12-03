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
private def c4012 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4012
      6 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4018 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4018
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4026 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4026
      5 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4031 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4031
      7 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4038 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4038
      6 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4044 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4044
      6 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4050 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4050
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4058 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4058
      6 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4064 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4064
      5 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4069 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4069
      6 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4075 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4075
      7 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4082 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4082
      6 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4088 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4088
      6 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4094 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4094
      3 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4097 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4097
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4099 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4099
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4101 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4101
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4103 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4103
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4105 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4105
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4107 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4107
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4109 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4109
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4111 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4111
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4113 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4113
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4115 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4115
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4117 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4117
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4119 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4119
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4121 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4121
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4123 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4123
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4125 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4125
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4127 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4127
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4129 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4129
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4131 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4131
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4133 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4133
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4135 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4135
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4137 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4137
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4139 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4139
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4141 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4141
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4143 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4143
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4145 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4145
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4147 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4147
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4149 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4149
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4151 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4151
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4153 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4153
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4155 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4155
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4157 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4157
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4159 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4159
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4161 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4161
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4163 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4163
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4165 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4165
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4167 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4167
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4169 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4169
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4171 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4171
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4173 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4173
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4175 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4175
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4177 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4177
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4179 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4179
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4181 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4181
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4183 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4183
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4185 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4185
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4187 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4187
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4189 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4189
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4191 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4191
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4193 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4193
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4195 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4195
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4197 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4197
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4199 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4199
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4201 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4201
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4203 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4203
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4205 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4205
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4207 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4207
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4209 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4209
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4211 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4211
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4213 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4213
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4215 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4215
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4217 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4217
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4219 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4219
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4221 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4221
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4223 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4223
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4225 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4225
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4227 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4227
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4229 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4229
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4231 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4231
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4233 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4233
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4235 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4235
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4237 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4237
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4239 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4239
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4241 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4241
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4243 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4243
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4245 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4245
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4247 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4247
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4249 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4249
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4251 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4251
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4253 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4253
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4255 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4255
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4257 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4257
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4259 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4259
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4261 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4261
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4263 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4263
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4265 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4265
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4267 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4267
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4269 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4269
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4271 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4271
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4273 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4273
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4275 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4275
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4277 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4277
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4279 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4279
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4281 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4281
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4283 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4283
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4285 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4285
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4287 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4287
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4289 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4289
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4291 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4291
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4293 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4293
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4295 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4295
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4297 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4297
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4299 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4299
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4301 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4301
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4303 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4303
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4305 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4305
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4307 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4307
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4309 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4309
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4311 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4311
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4313 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4313
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4315 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4315
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4317 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4317
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4319 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4319
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4321 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4321
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4323 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4323
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4325 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4325
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4327 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4327
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4329 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4329
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4331 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4331
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4333 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4333
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4335 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4335
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4337 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4337
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4339 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4339
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4341 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4341
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4343 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4343
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4345 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4345
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4347 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4347
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4349 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4349
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4351 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4351
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4353 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4353
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4355 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4355
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4357 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4357
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4359 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4359
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4361 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4361
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4363 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4363
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4365 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4365
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4367 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4367
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4369 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4369
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4371 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4371
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4373 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4373
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4375 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4375
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4377 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4377
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4379 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4379
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4381 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4381
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4383 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4383
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4385 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4385
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4387 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4387
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4389 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4389
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4391 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4391
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4393 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4393
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4395 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4395
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4397 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4397
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4399 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4399
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4401 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4401
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4403 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4403
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4405 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4405
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4407 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4407
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4409 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4409
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4411 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4411
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4413 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4413
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4415 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4415
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4417 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4417
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4419 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4419
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4421 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4421
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4423 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4423
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4425 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4425
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4427 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4427
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4429 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4429
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4431 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4431
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4433 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4433
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4435 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4435
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4437 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4437
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4439 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4439
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4441 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4441
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4443 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4443
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4445 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4445
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4447 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4447
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4449 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4449
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4451 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4451
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4453 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4453
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4455 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4455
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4457 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4457
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4459 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4459
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4461 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4461
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4463 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4463
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4465 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4465
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4467 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4467
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4469 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4469
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4471 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4471
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4473 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4473
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4475 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4475
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4477 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4477
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4479 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4479
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4481 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4481
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4483 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4483
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4485 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4485
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4487 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4487
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4489 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4489
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4491 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4491
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4493 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4493
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4495 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4495
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4497 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4497
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4499 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4499
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4501 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4501
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4503 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4503
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4505 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4505
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4507 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4507
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4509 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4509
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4511 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4511
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4513 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4513
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4515 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4515
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4517 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4517
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4519 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4519
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4521 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4521
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4523 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4523
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4525 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4525
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4527 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4527
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4529 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4529
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4531 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4531
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4533 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4533
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4535 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4535
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4537 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4537
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4539 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4539
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4541 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4541
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4543 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4543
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4545 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4545
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4547 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4547
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4549 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4549
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4551 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4551
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4553 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4553
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4555 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4555
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4557 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4557
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4559 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4559
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

private theorem joinChecks {lo mid hi : ℕ}
    (hl : ∀ n, lo ≤ n → n < mid → checkSelectedRow Twofold.dil2_8192 dil4_8192 packedWitness.choose n = true)
    (hr : ∀ n, mid ≤ n → n < hi → checkSelectedRow Twofold.dil2_8192 dil4_8192 packedWitness.choose n = true)
    (n : ℕ) (hlo : lo ≤ n) (hhi : n < hi) :
    checkSelectedRow Twofold.dil2_8192 dil4_8192 packedWitness.choose n = true := by
  by_cases h : n < mid
  · exact hl n hlo h
  · exact hr n (by omega) hhi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem verifiedRows :
    ∀ n, 4012 ≤ n → n < 4561 →
      checkSelectedRow Twofold.dil2_8192 dil4_8192 packedWitness.choose n = true :=
  (joinChecks (lo := 4012) (mid := 4315) (hi := 4561)
  (joinChecks (lo := 4012) (mid := 4191) (hi := 4315)
  (joinChecks (lo := 4012) (mid := 4129) (hi := 4191)
  (joinChecks (lo := 4012) (mid := 4099) (hi := 4129)
  (joinChecks (lo := 4012) (mid := 4058) (hi := 4099)
  (joinChecks (lo := 4012) (mid := 4031) (hi := 4058)
  (joinChecks (lo := 4012) (mid := 4018) (hi := 4031)
  (fun n hlo hhi => selectedBlock_at c4012.property hlo hhi)
  (joinChecks (lo := 4018) (mid := 4026) (hi := 4031)
  (fun n hlo hhi => selectedBlock_at c4018.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4026.property hlo hhi)))
  (joinChecks (lo := 4031) (mid := 4044) (hi := 4058)
  (joinChecks (lo := 4031) (mid := 4038) (hi := 4044)
  (fun n hlo hhi => selectedBlock_at c4031.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4038.property hlo hhi))
  (joinChecks (lo := 4044) (mid := 4050) (hi := 4058)
  (fun n hlo hhi => selectedBlock_at c4044.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4050.property hlo hhi))))
  (joinChecks (lo := 4058) (mid := 4082) (hi := 4099)
  (joinChecks (lo := 4058) (mid := 4069) (hi := 4082)
  (joinChecks (lo := 4058) (mid := 4064) (hi := 4069)
  (fun n hlo hhi => selectedBlock_at c4058.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4064.property hlo hhi))
  (joinChecks (lo := 4069) (mid := 4075) (hi := 4082)
  (fun n hlo hhi => selectedBlock_at c4069.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4075.property hlo hhi)))
  (joinChecks (lo := 4082) (mid := 4094) (hi := 4099)
  (joinChecks (lo := 4082) (mid := 4088) (hi := 4094)
  (fun n hlo hhi => selectedBlock_at c4082.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4088.property hlo hhi))
  (joinChecks (lo := 4094) (mid := 4097) (hi := 4099)
  (fun n hlo hhi => selectedBlock_at c4094.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4097.property hlo hhi)))))
  (joinChecks (lo := 4099) (mid := 4113) (hi := 4129)
  (joinChecks (lo := 4099) (mid := 4105) (hi := 4113)
  (joinChecks (lo := 4099) (mid := 4101) (hi := 4105)
  (fun n hlo hhi => selectedBlock_at c4099.property hlo hhi)
  (joinChecks (lo := 4101) (mid := 4103) (hi := 4105)
  (fun n hlo hhi => selectedBlock_at c4101.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4103.property hlo hhi)))
  (joinChecks (lo := 4105) (mid := 4109) (hi := 4113)
  (joinChecks (lo := 4105) (mid := 4107) (hi := 4109)
  (fun n hlo hhi => selectedBlock_at c4105.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4107.property hlo hhi))
  (joinChecks (lo := 4109) (mid := 4111) (hi := 4113)
  (fun n hlo hhi => selectedBlock_at c4109.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4111.property hlo hhi))))
  (joinChecks (lo := 4113) (mid := 4121) (hi := 4129)
  (joinChecks (lo := 4113) (mid := 4117) (hi := 4121)
  (joinChecks (lo := 4113) (mid := 4115) (hi := 4117)
  (fun n hlo hhi => selectedBlock_at c4113.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4115.property hlo hhi))
  (joinChecks (lo := 4117) (mid := 4119) (hi := 4121)
  (fun n hlo hhi => selectedBlock_at c4117.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4119.property hlo hhi)))
  (joinChecks (lo := 4121) (mid := 4125) (hi := 4129)
  (joinChecks (lo := 4121) (mid := 4123) (hi := 4125)
  (fun n hlo hhi => selectedBlock_at c4121.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4123.property hlo hhi))
  (joinChecks (lo := 4125) (mid := 4127) (hi := 4129)
  (fun n hlo hhi => selectedBlock_at c4125.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4127.property hlo hhi))))))
  (joinChecks (lo := 4129) (mid := 4159) (hi := 4191)
  (joinChecks (lo := 4129) (mid := 4143) (hi := 4159)
  (joinChecks (lo := 4129) (mid := 4135) (hi := 4143)
  (joinChecks (lo := 4129) (mid := 4131) (hi := 4135)
  (fun n hlo hhi => selectedBlock_at c4129.property hlo hhi)
  (joinChecks (lo := 4131) (mid := 4133) (hi := 4135)
  (fun n hlo hhi => selectedBlock_at c4131.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4133.property hlo hhi)))
  (joinChecks (lo := 4135) (mid := 4139) (hi := 4143)
  (joinChecks (lo := 4135) (mid := 4137) (hi := 4139)
  (fun n hlo hhi => selectedBlock_at c4135.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4137.property hlo hhi))
  (joinChecks (lo := 4139) (mid := 4141) (hi := 4143)
  (fun n hlo hhi => selectedBlock_at c4139.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4141.property hlo hhi))))
  (joinChecks (lo := 4143) (mid := 4151) (hi := 4159)
  (joinChecks (lo := 4143) (mid := 4147) (hi := 4151)
  (joinChecks (lo := 4143) (mid := 4145) (hi := 4147)
  (fun n hlo hhi => selectedBlock_at c4143.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4145.property hlo hhi))
  (joinChecks (lo := 4147) (mid := 4149) (hi := 4151)
  (fun n hlo hhi => selectedBlock_at c4147.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4149.property hlo hhi)))
  (joinChecks (lo := 4151) (mid := 4155) (hi := 4159)
  (joinChecks (lo := 4151) (mid := 4153) (hi := 4155)
  (fun n hlo hhi => selectedBlock_at c4151.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4153.property hlo hhi))
  (joinChecks (lo := 4155) (mid := 4157) (hi := 4159)
  (fun n hlo hhi => selectedBlock_at c4155.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4157.property hlo hhi)))))
  (joinChecks (lo := 4159) (mid := 4175) (hi := 4191)
  (joinChecks (lo := 4159) (mid := 4167) (hi := 4175)
  (joinChecks (lo := 4159) (mid := 4163) (hi := 4167)
  (joinChecks (lo := 4159) (mid := 4161) (hi := 4163)
  (fun n hlo hhi => selectedBlock_at c4159.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4161.property hlo hhi))
  (joinChecks (lo := 4163) (mid := 4165) (hi := 4167)
  (fun n hlo hhi => selectedBlock_at c4163.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4165.property hlo hhi)))
  (joinChecks (lo := 4167) (mid := 4171) (hi := 4175)
  (joinChecks (lo := 4167) (mid := 4169) (hi := 4171)
  (fun n hlo hhi => selectedBlock_at c4167.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4169.property hlo hhi))
  (joinChecks (lo := 4171) (mid := 4173) (hi := 4175)
  (fun n hlo hhi => selectedBlock_at c4171.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4173.property hlo hhi))))
  (joinChecks (lo := 4175) (mid := 4183) (hi := 4191)
  (joinChecks (lo := 4175) (mid := 4179) (hi := 4183)
  (joinChecks (lo := 4175) (mid := 4177) (hi := 4179)
  (fun n hlo hhi => selectedBlock_at c4175.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4177.property hlo hhi))
  (joinChecks (lo := 4179) (mid := 4181) (hi := 4183)
  (fun n hlo hhi => selectedBlock_at c4179.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4181.property hlo hhi)))
  (joinChecks (lo := 4183) (mid := 4187) (hi := 4191)
  (joinChecks (lo := 4183) (mid := 4185) (hi := 4187)
  (fun n hlo hhi => selectedBlock_at c4183.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4185.property hlo hhi))
  (joinChecks (lo := 4187) (mid := 4189) (hi := 4191)
  (fun n hlo hhi => selectedBlock_at c4187.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4189.property hlo hhi)))))))
  (joinChecks (lo := 4191) (mid := 4253) (hi := 4315)
  (joinChecks (lo := 4191) (mid := 4221) (hi := 4253)
  (joinChecks (lo := 4191) (mid := 4205) (hi := 4221)
  (joinChecks (lo := 4191) (mid := 4197) (hi := 4205)
  (joinChecks (lo := 4191) (mid := 4193) (hi := 4197)
  (fun n hlo hhi => selectedBlock_at c4191.property hlo hhi)
  (joinChecks (lo := 4193) (mid := 4195) (hi := 4197)
  (fun n hlo hhi => selectedBlock_at c4193.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4195.property hlo hhi)))
  (joinChecks (lo := 4197) (mid := 4201) (hi := 4205)
  (joinChecks (lo := 4197) (mid := 4199) (hi := 4201)
  (fun n hlo hhi => selectedBlock_at c4197.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4199.property hlo hhi))
  (joinChecks (lo := 4201) (mid := 4203) (hi := 4205)
  (fun n hlo hhi => selectedBlock_at c4201.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4203.property hlo hhi))))
  (joinChecks (lo := 4205) (mid := 4213) (hi := 4221)
  (joinChecks (lo := 4205) (mid := 4209) (hi := 4213)
  (joinChecks (lo := 4205) (mid := 4207) (hi := 4209)
  (fun n hlo hhi => selectedBlock_at c4205.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4207.property hlo hhi))
  (joinChecks (lo := 4209) (mid := 4211) (hi := 4213)
  (fun n hlo hhi => selectedBlock_at c4209.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4211.property hlo hhi)))
  (joinChecks (lo := 4213) (mid := 4217) (hi := 4221)
  (joinChecks (lo := 4213) (mid := 4215) (hi := 4217)
  (fun n hlo hhi => selectedBlock_at c4213.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4215.property hlo hhi))
  (joinChecks (lo := 4217) (mid := 4219) (hi := 4221)
  (fun n hlo hhi => selectedBlock_at c4217.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4219.property hlo hhi)))))
  (joinChecks (lo := 4221) (mid := 4237) (hi := 4253)
  (joinChecks (lo := 4221) (mid := 4229) (hi := 4237)
  (joinChecks (lo := 4221) (mid := 4225) (hi := 4229)
  (joinChecks (lo := 4221) (mid := 4223) (hi := 4225)
  (fun n hlo hhi => selectedBlock_at c4221.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4223.property hlo hhi))
  (joinChecks (lo := 4225) (mid := 4227) (hi := 4229)
  (fun n hlo hhi => selectedBlock_at c4225.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4227.property hlo hhi)))
  (joinChecks (lo := 4229) (mid := 4233) (hi := 4237)
  (joinChecks (lo := 4229) (mid := 4231) (hi := 4233)
  (fun n hlo hhi => selectedBlock_at c4229.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4231.property hlo hhi))
  (joinChecks (lo := 4233) (mid := 4235) (hi := 4237)
  (fun n hlo hhi => selectedBlock_at c4233.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4235.property hlo hhi))))
  (joinChecks (lo := 4237) (mid := 4245) (hi := 4253)
  (joinChecks (lo := 4237) (mid := 4241) (hi := 4245)
  (joinChecks (lo := 4237) (mid := 4239) (hi := 4241)
  (fun n hlo hhi => selectedBlock_at c4237.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4239.property hlo hhi))
  (joinChecks (lo := 4241) (mid := 4243) (hi := 4245)
  (fun n hlo hhi => selectedBlock_at c4241.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4243.property hlo hhi)))
  (joinChecks (lo := 4245) (mid := 4249) (hi := 4253)
  (joinChecks (lo := 4245) (mid := 4247) (hi := 4249)
  (fun n hlo hhi => selectedBlock_at c4245.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4247.property hlo hhi))
  (joinChecks (lo := 4249) (mid := 4251) (hi := 4253)
  (fun n hlo hhi => selectedBlock_at c4249.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4251.property hlo hhi))))))
  (joinChecks (lo := 4253) (mid := 4283) (hi := 4315)
  (joinChecks (lo := 4253) (mid := 4267) (hi := 4283)
  (joinChecks (lo := 4253) (mid := 4259) (hi := 4267)
  (joinChecks (lo := 4253) (mid := 4255) (hi := 4259)
  (fun n hlo hhi => selectedBlock_at c4253.property hlo hhi)
  (joinChecks (lo := 4255) (mid := 4257) (hi := 4259)
  (fun n hlo hhi => selectedBlock_at c4255.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4257.property hlo hhi)))
  (joinChecks (lo := 4259) (mid := 4263) (hi := 4267)
  (joinChecks (lo := 4259) (mid := 4261) (hi := 4263)
  (fun n hlo hhi => selectedBlock_at c4259.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4261.property hlo hhi))
  (joinChecks (lo := 4263) (mid := 4265) (hi := 4267)
  (fun n hlo hhi => selectedBlock_at c4263.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4265.property hlo hhi))))
  (joinChecks (lo := 4267) (mid := 4275) (hi := 4283)
  (joinChecks (lo := 4267) (mid := 4271) (hi := 4275)
  (joinChecks (lo := 4267) (mid := 4269) (hi := 4271)
  (fun n hlo hhi => selectedBlock_at c4267.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4269.property hlo hhi))
  (joinChecks (lo := 4271) (mid := 4273) (hi := 4275)
  (fun n hlo hhi => selectedBlock_at c4271.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4273.property hlo hhi)))
  (joinChecks (lo := 4275) (mid := 4279) (hi := 4283)
  (joinChecks (lo := 4275) (mid := 4277) (hi := 4279)
  (fun n hlo hhi => selectedBlock_at c4275.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4277.property hlo hhi))
  (joinChecks (lo := 4279) (mid := 4281) (hi := 4283)
  (fun n hlo hhi => selectedBlock_at c4279.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4281.property hlo hhi)))))
  (joinChecks (lo := 4283) (mid := 4299) (hi := 4315)
  (joinChecks (lo := 4283) (mid := 4291) (hi := 4299)
  (joinChecks (lo := 4283) (mid := 4287) (hi := 4291)
  (joinChecks (lo := 4283) (mid := 4285) (hi := 4287)
  (fun n hlo hhi => selectedBlock_at c4283.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4285.property hlo hhi))
  (joinChecks (lo := 4287) (mid := 4289) (hi := 4291)
  (fun n hlo hhi => selectedBlock_at c4287.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4289.property hlo hhi)))
  (joinChecks (lo := 4291) (mid := 4295) (hi := 4299)
  (joinChecks (lo := 4291) (mid := 4293) (hi := 4295)
  (fun n hlo hhi => selectedBlock_at c4291.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4293.property hlo hhi))
  (joinChecks (lo := 4295) (mid := 4297) (hi := 4299)
  (fun n hlo hhi => selectedBlock_at c4295.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4297.property hlo hhi))))
  (joinChecks (lo := 4299) (mid := 4307) (hi := 4315)
  (joinChecks (lo := 4299) (mid := 4303) (hi := 4307)
  (joinChecks (lo := 4299) (mid := 4301) (hi := 4303)
  (fun n hlo hhi => selectedBlock_at c4299.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4301.property hlo hhi))
  (joinChecks (lo := 4303) (mid := 4305) (hi := 4307)
  (fun n hlo hhi => selectedBlock_at c4303.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4305.property hlo hhi)))
  (joinChecks (lo := 4307) (mid := 4311) (hi := 4315)
  (joinChecks (lo := 4307) (mid := 4309) (hi := 4311)
  (fun n hlo hhi => selectedBlock_at c4307.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4309.property hlo hhi))
  (joinChecks (lo := 4311) (mid := 4313) (hi := 4315)
  (fun n hlo hhi => selectedBlock_at c4311.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4313.property hlo hhi))))))))
  (joinChecks (lo := 4315) (mid := 4437) (hi := 4561)
  (joinChecks (lo := 4315) (mid := 4375) (hi := 4437)
  (joinChecks (lo := 4315) (mid := 4345) (hi := 4375)
  (joinChecks (lo := 4315) (mid := 4329) (hi := 4345)
  (joinChecks (lo := 4315) (mid := 4321) (hi := 4329)
  (joinChecks (lo := 4315) (mid := 4317) (hi := 4321)
  (fun n hlo hhi => selectedBlock_at c4315.property hlo hhi)
  (joinChecks (lo := 4317) (mid := 4319) (hi := 4321)
  (fun n hlo hhi => selectedBlock_at c4317.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4319.property hlo hhi)))
  (joinChecks (lo := 4321) (mid := 4325) (hi := 4329)
  (joinChecks (lo := 4321) (mid := 4323) (hi := 4325)
  (fun n hlo hhi => selectedBlock_at c4321.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4323.property hlo hhi))
  (joinChecks (lo := 4325) (mid := 4327) (hi := 4329)
  (fun n hlo hhi => selectedBlock_at c4325.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4327.property hlo hhi))))
  (joinChecks (lo := 4329) (mid := 4337) (hi := 4345)
  (joinChecks (lo := 4329) (mid := 4333) (hi := 4337)
  (joinChecks (lo := 4329) (mid := 4331) (hi := 4333)
  (fun n hlo hhi => selectedBlock_at c4329.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4331.property hlo hhi))
  (joinChecks (lo := 4333) (mid := 4335) (hi := 4337)
  (fun n hlo hhi => selectedBlock_at c4333.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4335.property hlo hhi)))
  (joinChecks (lo := 4337) (mid := 4341) (hi := 4345)
  (joinChecks (lo := 4337) (mid := 4339) (hi := 4341)
  (fun n hlo hhi => selectedBlock_at c4337.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4339.property hlo hhi))
  (joinChecks (lo := 4341) (mid := 4343) (hi := 4345)
  (fun n hlo hhi => selectedBlock_at c4341.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4343.property hlo hhi)))))
  (joinChecks (lo := 4345) (mid := 4359) (hi := 4375)
  (joinChecks (lo := 4345) (mid := 4351) (hi := 4359)
  (joinChecks (lo := 4345) (mid := 4347) (hi := 4351)
  (fun n hlo hhi => selectedBlock_at c4345.property hlo hhi)
  (joinChecks (lo := 4347) (mid := 4349) (hi := 4351)
  (fun n hlo hhi => selectedBlock_at c4347.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4349.property hlo hhi)))
  (joinChecks (lo := 4351) (mid := 4355) (hi := 4359)
  (joinChecks (lo := 4351) (mid := 4353) (hi := 4355)
  (fun n hlo hhi => selectedBlock_at c4351.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4353.property hlo hhi))
  (joinChecks (lo := 4355) (mid := 4357) (hi := 4359)
  (fun n hlo hhi => selectedBlock_at c4355.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4357.property hlo hhi))))
  (joinChecks (lo := 4359) (mid := 4367) (hi := 4375)
  (joinChecks (lo := 4359) (mid := 4363) (hi := 4367)
  (joinChecks (lo := 4359) (mid := 4361) (hi := 4363)
  (fun n hlo hhi => selectedBlock_at c4359.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4361.property hlo hhi))
  (joinChecks (lo := 4363) (mid := 4365) (hi := 4367)
  (fun n hlo hhi => selectedBlock_at c4363.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4365.property hlo hhi)))
  (joinChecks (lo := 4367) (mid := 4371) (hi := 4375)
  (joinChecks (lo := 4367) (mid := 4369) (hi := 4371)
  (fun n hlo hhi => selectedBlock_at c4367.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4369.property hlo hhi))
  (joinChecks (lo := 4371) (mid := 4373) (hi := 4375)
  (fun n hlo hhi => selectedBlock_at c4371.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4373.property hlo hhi))))))
  (joinChecks (lo := 4375) (mid := 4405) (hi := 4437)
  (joinChecks (lo := 4375) (mid := 4389) (hi := 4405)
  (joinChecks (lo := 4375) (mid := 4381) (hi := 4389)
  (joinChecks (lo := 4375) (mid := 4377) (hi := 4381)
  (fun n hlo hhi => selectedBlock_at c4375.property hlo hhi)
  (joinChecks (lo := 4377) (mid := 4379) (hi := 4381)
  (fun n hlo hhi => selectedBlock_at c4377.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4379.property hlo hhi)))
  (joinChecks (lo := 4381) (mid := 4385) (hi := 4389)
  (joinChecks (lo := 4381) (mid := 4383) (hi := 4385)
  (fun n hlo hhi => selectedBlock_at c4381.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4383.property hlo hhi))
  (joinChecks (lo := 4385) (mid := 4387) (hi := 4389)
  (fun n hlo hhi => selectedBlock_at c4385.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4387.property hlo hhi))))
  (joinChecks (lo := 4389) (mid := 4397) (hi := 4405)
  (joinChecks (lo := 4389) (mid := 4393) (hi := 4397)
  (joinChecks (lo := 4389) (mid := 4391) (hi := 4393)
  (fun n hlo hhi => selectedBlock_at c4389.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4391.property hlo hhi))
  (joinChecks (lo := 4393) (mid := 4395) (hi := 4397)
  (fun n hlo hhi => selectedBlock_at c4393.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4395.property hlo hhi)))
  (joinChecks (lo := 4397) (mid := 4401) (hi := 4405)
  (joinChecks (lo := 4397) (mid := 4399) (hi := 4401)
  (fun n hlo hhi => selectedBlock_at c4397.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4399.property hlo hhi))
  (joinChecks (lo := 4401) (mid := 4403) (hi := 4405)
  (fun n hlo hhi => selectedBlock_at c4401.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4403.property hlo hhi)))))
  (joinChecks (lo := 4405) (mid := 4421) (hi := 4437)
  (joinChecks (lo := 4405) (mid := 4413) (hi := 4421)
  (joinChecks (lo := 4405) (mid := 4409) (hi := 4413)
  (joinChecks (lo := 4405) (mid := 4407) (hi := 4409)
  (fun n hlo hhi => selectedBlock_at c4405.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4407.property hlo hhi))
  (joinChecks (lo := 4409) (mid := 4411) (hi := 4413)
  (fun n hlo hhi => selectedBlock_at c4409.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4411.property hlo hhi)))
  (joinChecks (lo := 4413) (mid := 4417) (hi := 4421)
  (joinChecks (lo := 4413) (mid := 4415) (hi := 4417)
  (fun n hlo hhi => selectedBlock_at c4413.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4415.property hlo hhi))
  (joinChecks (lo := 4417) (mid := 4419) (hi := 4421)
  (fun n hlo hhi => selectedBlock_at c4417.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4419.property hlo hhi))))
  (joinChecks (lo := 4421) (mid := 4429) (hi := 4437)
  (joinChecks (lo := 4421) (mid := 4425) (hi := 4429)
  (joinChecks (lo := 4421) (mid := 4423) (hi := 4425)
  (fun n hlo hhi => selectedBlock_at c4421.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4423.property hlo hhi))
  (joinChecks (lo := 4425) (mid := 4427) (hi := 4429)
  (fun n hlo hhi => selectedBlock_at c4425.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4427.property hlo hhi)))
  (joinChecks (lo := 4429) (mid := 4433) (hi := 4437)
  (joinChecks (lo := 4429) (mid := 4431) (hi := 4433)
  (fun n hlo hhi => selectedBlock_at c4429.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4431.property hlo hhi))
  (joinChecks (lo := 4433) (mid := 4435) (hi := 4437)
  (fun n hlo hhi => selectedBlock_at c4433.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4435.property hlo hhi)))))))
  (joinChecks (lo := 4437) (mid := 4499) (hi := 4561)
  (joinChecks (lo := 4437) (mid := 4467) (hi := 4499)
  (joinChecks (lo := 4437) (mid := 4451) (hi := 4467)
  (joinChecks (lo := 4437) (mid := 4443) (hi := 4451)
  (joinChecks (lo := 4437) (mid := 4439) (hi := 4443)
  (fun n hlo hhi => selectedBlock_at c4437.property hlo hhi)
  (joinChecks (lo := 4439) (mid := 4441) (hi := 4443)
  (fun n hlo hhi => selectedBlock_at c4439.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4441.property hlo hhi)))
  (joinChecks (lo := 4443) (mid := 4447) (hi := 4451)
  (joinChecks (lo := 4443) (mid := 4445) (hi := 4447)
  (fun n hlo hhi => selectedBlock_at c4443.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4445.property hlo hhi))
  (joinChecks (lo := 4447) (mid := 4449) (hi := 4451)
  (fun n hlo hhi => selectedBlock_at c4447.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4449.property hlo hhi))))
  (joinChecks (lo := 4451) (mid := 4459) (hi := 4467)
  (joinChecks (lo := 4451) (mid := 4455) (hi := 4459)
  (joinChecks (lo := 4451) (mid := 4453) (hi := 4455)
  (fun n hlo hhi => selectedBlock_at c4451.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4453.property hlo hhi))
  (joinChecks (lo := 4455) (mid := 4457) (hi := 4459)
  (fun n hlo hhi => selectedBlock_at c4455.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4457.property hlo hhi)))
  (joinChecks (lo := 4459) (mid := 4463) (hi := 4467)
  (joinChecks (lo := 4459) (mid := 4461) (hi := 4463)
  (fun n hlo hhi => selectedBlock_at c4459.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4461.property hlo hhi))
  (joinChecks (lo := 4463) (mid := 4465) (hi := 4467)
  (fun n hlo hhi => selectedBlock_at c4463.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4465.property hlo hhi)))))
  (joinChecks (lo := 4467) (mid := 4483) (hi := 4499)
  (joinChecks (lo := 4467) (mid := 4475) (hi := 4483)
  (joinChecks (lo := 4467) (mid := 4471) (hi := 4475)
  (joinChecks (lo := 4467) (mid := 4469) (hi := 4471)
  (fun n hlo hhi => selectedBlock_at c4467.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4469.property hlo hhi))
  (joinChecks (lo := 4471) (mid := 4473) (hi := 4475)
  (fun n hlo hhi => selectedBlock_at c4471.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4473.property hlo hhi)))
  (joinChecks (lo := 4475) (mid := 4479) (hi := 4483)
  (joinChecks (lo := 4475) (mid := 4477) (hi := 4479)
  (fun n hlo hhi => selectedBlock_at c4475.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4477.property hlo hhi))
  (joinChecks (lo := 4479) (mid := 4481) (hi := 4483)
  (fun n hlo hhi => selectedBlock_at c4479.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4481.property hlo hhi))))
  (joinChecks (lo := 4483) (mid := 4491) (hi := 4499)
  (joinChecks (lo := 4483) (mid := 4487) (hi := 4491)
  (joinChecks (lo := 4483) (mid := 4485) (hi := 4487)
  (fun n hlo hhi => selectedBlock_at c4483.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4485.property hlo hhi))
  (joinChecks (lo := 4487) (mid := 4489) (hi := 4491)
  (fun n hlo hhi => selectedBlock_at c4487.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4489.property hlo hhi)))
  (joinChecks (lo := 4491) (mid := 4495) (hi := 4499)
  (joinChecks (lo := 4491) (mid := 4493) (hi := 4495)
  (fun n hlo hhi => selectedBlock_at c4491.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4493.property hlo hhi))
  (joinChecks (lo := 4495) (mid := 4497) (hi := 4499)
  (fun n hlo hhi => selectedBlock_at c4495.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4497.property hlo hhi))))))
  (joinChecks (lo := 4499) (mid := 4529) (hi := 4561)
  (joinChecks (lo := 4499) (mid := 4513) (hi := 4529)
  (joinChecks (lo := 4499) (mid := 4505) (hi := 4513)
  (joinChecks (lo := 4499) (mid := 4501) (hi := 4505)
  (fun n hlo hhi => selectedBlock_at c4499.property hlo hhi)
  (joinChecks (lo := 4501) (mid := 4503) (hi := 4505)
  (fun n hlo hhi => selectedBlock_at c4501.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4503.property hlo hhi)))
  (joinChecks (lo := 4505) (mid := 4509) (hi := 4513)
  (joinChecks (lo := 4505) (mid := 4507) (hi := 4509)
  (fun n hlo hhi => selectedBlock_at c4505.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4507.property hlo hhi))
  (joinChecks (lo := 4509) (mid := 4511) (hi := 4513)
  (fun n hlo hhi => selectedBlock_at c4509.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4511.property hlo hhi))))
  (joinChecks (lo := 4513) (mid := 4521) (hi := 4529)
  (joinChecks (lo := 4513) (mid := 4517) (hi := 4521)
  (joinChecks (lo := 4513) (mid := 4515) (hi := 4517)
  (fun n hlo hhi => selectedBlock_at c4513.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4515.property hlo hhi))
  (joinChecks (lo := 4517) (mid := 4519) (hi := 4521)
  (fun n hlo hhi => selectedBlock_at c4517.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4519.property hlo hhi)))
  (joinChecks (lo := 4521) (mid := 4525) (hi := 4529)
  (joinChecks (lo := 4521) (mid := 4523) (hi := 4525)
  (fun n hlo hhi => selectedBlock_at c4521.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4523.property hlo hhi))
  (joinChecks (lo := 4525) (mid := 4527) (hi := 4529)
  (fun n hlo hhi => selectedBlock_at c4525.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4527.property hlo hhi)))))
  (joinChecks (lo := 4529) (mid := 4545) (hi := 4561)
  (joinChecks (lo := 4529) (mid := 4537) (hi := 4545)
  (joinChecks (lo := 4529) (mid := 4533) (hi := 4537)
  (joinChecks (lo := 4529) (mid := 4531) (hi := 4533)
  (fun n hlo hhi => selectedBlock_at c4529.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4531.property hlo hhi))
  (joinChecks (lo := 4533) (mid := 4535) (hi := 4537)
  (fun n hlo hhi => selectedBlock_at c4533.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4535.property hlo hhi)))
  (joinChecks (lo := 4537) (mid := 4541) (hi := 4545)
  (joinChecks (lo := 4537) (mid := 4539) (hi := 4541)
  (fun n hlo hhi => selectedBlock_at c4537.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4539.property hlo hhi))
  (joinChecks (lo := 4541) (mid := 4543) (hi := 4545)
  (fun n hlo hhi => selectedBlock_at c4541.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4543.property hlo hhi))))
  (joinChecks (lo := 4545) (mid := 4553) (hi := 4561)
  (joinChecks (lo := 4545) (mid := 4549) (hi := 4553)
  (joinChecks (lo := 4545) (mid := 4547) (hi := 4549)
  (fun n hlo hhi => selectedBlock_at c4545.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4547.property hlo hhi))
  (joinChecks (lo := 4549) (mid := 4551) (hi := 4553)
  (fun n hlo hhi => selectedBlock_at c4549.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4551.property hlo hhi)))
  (joinChecks (lo := 4553) (mid := 4557) (hi := 4561)
  (joinChecks (lo := 4553) (mid := 4555) (hi := 4557)
  (fun n hlo hhi => selectedBlock_at c4553.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4555.property hlo hhi))
  (joinChecks (lo := 4557) (mid := 4559) (hi := 4561)
  (fun n hlo hhi => selectedBlock_at c4557.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4559.property hlo hhi)))))))))

end UltraScoutPenta.Coprime

theorem OMA.solution : OMA.R_oeis_a344146_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro n q hlo hhi hodd hproper hprime hdiv hlong
  have hrow := UltraScoutPenta.Coprime.verifiedRows n hlo hhi
  have hmem := UltraScoutPenta.Coprime.selected_schedule_member
    (by omega) hodd hproper hprime hdiv hlong
  exact UltraScoutPenta.Coprime.selectedRow_sound (n := n) (j := n / q)
    UltraScoutPenta.Coprime.Twofold.benchmark_dilation_bit UltraScoutPenta.Coprime.benchmark_dilation_bit (by omega) (by omega) (by omega) hrow hmem
