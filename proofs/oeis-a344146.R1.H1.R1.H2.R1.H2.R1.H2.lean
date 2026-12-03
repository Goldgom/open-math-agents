import OMAReductions.R_oeis_a344146_R1_H1_R1_H2_R1_H2_R1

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
private def c256 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 256
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c264 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 264
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c272 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 272
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c280 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 280
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c288 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 288
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c296 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 296
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c304 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 304
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c312 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 312
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c320 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 320
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c328 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 328
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c336 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 336
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c344 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 344
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c352 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 352
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c360 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 360
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c368 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 368
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c376 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 376
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c384 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 384
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c392 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 392
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c400 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 400
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c408 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 408
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c416 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 416
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c424 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 424
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c432 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 432
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c440 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 440
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c448 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 448
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c456 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 456
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c464 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 464
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c472 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 472
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c480 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 480
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c488 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 488
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c496 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 496
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c504 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 504
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c512 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 512
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c520 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 520
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c528 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 528
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c536 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 536
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c544 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 544
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c552 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 552
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c560 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 560
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c568 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 568
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c576 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 576
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c584 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 584
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c592 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 592
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c600 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 600
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c608 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 608
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c616 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 616
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c624 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 624
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c632 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 632
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c640 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 640
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c648 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 648
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c656 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 656
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c664 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 664
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c672 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 672
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c680 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 680
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c688 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 688
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c696 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 696
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c704 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 704
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c712 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 712
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c720 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 720
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c728 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 728
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c736 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 736
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c744 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 744
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c752 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 752
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c760 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 760
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c768 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 768
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c776 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 776
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c784 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 784
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c792 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 792
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c800 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 800
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c808 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 808
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c816 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 816
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c824 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 824
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c832 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 832
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c840 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 840
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c848 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 848
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c856 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 856
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c864 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 864
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c872 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 872
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c880 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 880
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c888 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 888
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c896 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 896
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c904 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 904
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c912 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 912
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c920 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 920
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c928 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 928
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c936 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 936
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c944 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 944
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c952 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 952
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c960 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 960
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c968 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 968
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c976 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 976
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c984 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 984
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c992 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 992
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1000 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1000
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1008 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1008
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1016 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1016
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1024 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1024
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1032 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1032
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1040 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1040
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1048 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1048
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1056 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1056
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1064 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1064
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1072 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1072
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1080 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1080
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1088 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1088
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1096 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1096
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1104 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1104
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1112 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1112
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1120 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1120
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1128 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1128
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1136 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1136
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1144 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1144
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1152 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1152
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1160 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1160
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1168 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1168
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1176 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1176
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1184 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1184
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1192 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1192
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1200 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1200
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1208 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1208
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1216 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1216
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1224 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1224
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1232 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1232
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1240 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1240
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1248 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1248
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1256 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1256
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1264 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1264
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1272 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1272
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1280 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1280
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1288 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1288
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1296 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1296
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1304 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1304
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1312 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1312
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1320 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1320
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1328 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1328
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1336 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1336
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1344 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1344
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1352 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1352
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1360 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1360
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1368 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1368
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1376 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1376
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1384 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1384
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1392 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1392
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1400 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1400
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1408 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1408
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1416 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1416
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1424 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1424
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1432 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1432
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1440 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1440
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1448 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1448
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1456 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1456
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1464 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1464
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1472 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1472
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1480 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1480
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1488 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1488
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1496 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1496
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1504 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1504
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1512 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1512
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1520 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1520
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1528 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1528
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1536 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1536
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1544 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1544
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1552 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1552
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1560 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1560
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1568 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1568
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1576 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1576
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1584 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1584
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1592 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1592
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1600 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1600
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1608 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1608
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1616 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1616
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1624 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1624
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1632 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1632
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1640 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1640
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1648 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1648
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1656 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1656
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1664 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1664
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1672 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1672
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1680 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1680
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1688 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1688
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1696 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1696
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1704 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1704
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1712 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1712
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1720 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1720
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1728 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1728
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1736 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1736
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1744 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1744
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1752 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1752
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1760 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1760
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1768 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1768
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1776 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1776
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1784 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1784
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1792 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1792
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1800 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1800
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1808 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1808
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1816 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1816
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1824 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1824
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1832 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1832
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1840 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1840
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1848 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1848
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1856 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1856
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1864 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1864
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1872 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1872
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1880 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1880
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1888 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1888
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1896 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1896
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1904 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1904
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1912 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1912
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1920 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1920
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1928 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1928
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1936 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1936
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1944 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1944
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1952 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1952
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1960 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1960
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1968 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1968
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1976 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1976
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1984 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1984
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c1992 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 1992
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2000 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2000
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2008 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2008
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2016 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2016
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2024 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2024
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2032 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2032
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2040 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2040
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2048 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2048
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2056 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2056
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2064 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2064
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2072 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2072
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2080 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2080
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2088 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2088
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2096 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2096
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2104 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2104
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2112 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2112
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2120 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2120
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2128 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2128
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2136 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2136
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2144 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2144
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2152 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2152
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2160 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2160
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2168 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2168
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2176 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2176
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2184 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2184
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2192 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2192
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2200 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2200
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2208 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2208
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2216 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2216
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2224 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2224
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2232 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2232
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2240 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2240
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2248 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2248
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2256 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2256
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2264 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2264
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2272 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2272
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2280 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2280
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2288 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2288
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2296 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2296
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2304 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2304
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2312 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2312
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2320 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2320
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2328 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2328
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2336 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2336
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2344 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2344
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2352 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2352
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2360 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2360
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2368 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2368
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2376 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2376
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2384 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2384
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2392 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2392
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2400 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2400
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2408 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2408
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2416 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2416
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2424 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2424
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2432 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2432
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2440 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2440
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2448 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2448
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2456 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2456
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2464 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2464
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2472 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2472
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2480 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2480
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2488 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2488
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2496 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2496
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2504 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2504
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2512 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2512
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2520 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2520
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2528 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2528
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2536 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2536
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2544 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2544
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2552 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2552
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2560 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2560
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2568 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2568
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2576 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2576
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2584 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2584
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2592 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2592
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2600 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2600
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2608 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2608
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2616 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2616
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2624 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2624
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2632 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2632
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2640 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2640
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2648 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2648
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2656 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2656
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2664 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2664
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2672 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2672
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2680 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2680
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2688 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2688
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2696 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2696
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2704 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2704
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2712 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2712
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2720 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2720
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2728 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2728
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2736 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2736
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2744 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2744
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2752 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2752
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2760 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2760
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2768 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2768
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2776 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2776
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2784 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2784
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2792 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2792
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2800 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2800
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2808 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2808
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2816 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2816
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2824 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2824
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2832 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2832
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2840 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2840
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2848 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2848
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2856 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2856
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2864 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2864
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2872 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2872
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2880 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2880
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2888 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2888
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2896 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2896
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2904 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2904
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2912 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2912
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2920 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2920
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2928 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2928
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2936 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2936
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2944 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2944
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2952 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2952
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2960 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2960
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2968 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2968
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2976 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2976
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2984 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2984
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c2992 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 2992
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3000 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3000
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3008 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3008
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3016 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3016
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3024 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3024
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3032 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3032
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3040 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3040
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3048 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3048
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3056 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3056
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3064 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3064
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3072 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3072
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3080 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3080
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3088 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3088
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3096 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3096
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3104 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3104
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3112 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3112
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3120 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3120
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3128 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3128
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3136 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3136
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3144 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3144
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3152 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3152
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3160 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3160
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3168 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3168
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3176 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3176
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3184 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3184
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3192 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3192
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3200 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3200
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3208 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3208
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3216 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3216
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3224 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3224
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3232 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3232
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3240 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3240
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3248 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3248
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3256 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3256
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3264 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3264
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3272 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3272
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3280 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3280
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3288 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3288
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3296 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3296
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3304 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3304
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3312 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3312
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3320 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3320
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3328 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3328
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3336 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3336
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3344 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3344
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3352 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3352
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3360 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3360
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3368 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3368
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3376 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3376
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3384 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3384
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3392 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3392
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3400 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3400
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3408 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3408
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3416 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3416
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3424 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3424
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3432 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3432
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3440 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3440
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3448 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3448
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3456 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3456
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3464 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3464
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3472 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3472
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3480 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3480
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3488 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3488
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3496 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3496
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3504 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3504
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3512 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3512
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3520 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3520
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3528 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3528
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3536 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3536
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3544 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3544
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3552 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3552
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3560 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3560
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3568 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3568
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3576 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3576
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3584 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3584
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3592 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3592
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3600 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3600
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3608 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3608
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3616 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3616
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3624 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3624
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3632 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3632
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3640 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3640
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3648 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3648
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3656 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3656
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3664 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3664
      8 = true} := by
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
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3688 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3688
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3696 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3696
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3704 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_4096 dil4_4096 packedWitness.choose 3704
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
    ∀ n, 256 ≤ n → n < 3708 →
      checkSelectedRow Twofold.dil2_4096 dil4_4096 packedWitness.choose n = true :=
  (joinChecks (lo := 256) (mid := 1984) (hi := 3708)
  (joinChecks (lo := 256) (mid := 1120) (hi := 1984)
  (joinChecks (lo := 256) (mid := 688) (hi := 1120)
  (joinChecks (lo := 256) (mid := 472) (hi := 688)
  (joinChecks (lo := 256) (mid := 360) (hi := 472)
  (joinChecks (lo := 256) (mid := 304) (hi := 360)
  (joinChecks (lo := 256) (mid := 280) (hi := 304)
  (joinChecks (lo := 256) (mid := 264) (hi := 280)
  (fun n hlo hhi => selectedBlock_at c256.property hlo hhi)
  (joinChecks (lo := 264) (mid := 272) (hi := 280)
  (fun n hlo hhi => selectedBlock_at c264.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c272.property hlo hhi)))
  (joinChecks (lo := 280) (mid := 288) (hi := 304)
  (fun n hlo hhi => selectedBlock_at c280.property hlo hhi)
  (joinChecks (lo := 288) (mid := 296) (hi := 304)
  (fun n hlo hhi => selectedBlock_at c288.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c296.property hlo hhi))))
  (joinChecks (lo := 304) (mid := 328) (hi := 360)
  (joinChecks (lo := 304) (mid := 312) (hi := 328)
  (fun n hlo hhi => selectedBlock_at c304.property hlo hhi)
  (joinChecks (lo := 312) (mid := 320) (hi := 328)
  (fun n hlo hhi => selectedBlock_at c312.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c320.property hlo hhi)))
  (joinChecks (lo := 328) (mid := 344) (hi := 360)
  (joinChecks (lo := 328) (mid := 336) (hi := 344)
  (fun n hlo hhi => selectedBlock_at c328.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c336.property hlo hhi))
  (joinChecks (lo := 344) (mid := 352) (hi := 360)
  (fun n hlo hhi => selectedBlock_at c344.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c352.property hlo hhi)))))
  (joinChecks (lo := 360) (mid := 416) (hi := 472)
  (joinChecks (lo := 360) (mid := 384) (hi := 416)
  (joinChecks (lo := 360) (mid := 368) (hi := 384)
  (fun n hlo hhi => selectedBlock_at c360.property hlo hhi)
  (joinChecks (lo := 368) (mid := 376) (hi := 384)
  (fun n hlo hhi => selectedBlock_at c368.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c376.property hlo hhi)))
  (joinChecks (lo := 384) (mid := 400) (hi := 416)
  (joinChecks (lo := 384) (mid := 392) (hi := 400)
  (fun n hlo hhi => selectedBlock_at c384.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c392.property hlo hhi))
  (joinChecks (lo := 400) (mid := 408) (hi := 416)
  (fun n hlo hhi => selectedBlock_at c400.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c408.property hlo hhi))))
  (joinChecks (lo := 416) (mid := 440) (hi := 472)
  (joinChecks (lo := 416) (mid := 424) (hi := 440)
  (fun n hlo hhi => selectedBlock_at c416.property hlo hhi)
  (joinChecks (lo := 424) (mid := 432) (hi := 440)
  (fun n hlo hhi => selectedBlock_at c424.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c432.property hlo hhi)))
  (joinChecks (lo := 440) (mid := 456) (hi := 472)
  (joinChecks (lo := 440) (mid := 448) (hi := 456)
  (fun n hlo hhi => selectedBlock_at c440.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c448.property hlo hhi))
  (joinChecks (lo := 456) (mid := 464) (hi := 472)
  (fun n hlo hhi => selectedBlock_at c456.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c464.property hlo hhi))))))
  (joinChecks (lo := 472) (mid := 576) (hi := 688)
  (joinChecks (lo := 472) (mid := 520) (hi := 576)
  (joinChecks (lo := 472) (mid := 496) (hi := 520)
  (joinChecks (lo := 472) (mid := 480) (hi := 496)
  (fun n hlo hhi => selectedBlock_at c472.property hlo hhi)
  (joinChecks (lo := 480) (mid := 488) (hi := 496)
  (fun n hlo hhi => selectedBlock_at c480.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c488.property hlo hhi)))
  (joinChecks (lo := 496) (mid := 504) (hi := 520)
  (fun n hlo hhi => selectedBlock_at c496.property hlo hhi)
  (joinChecks (lo := 504) (mid := 512) (hi := 520)
  (fun n hlo hhi => selectedBlock_at c504.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c512.property hlo hhi))))
  (joinChecks (lo := 520) (mid := 544) (hi := 576)
  (joinChecks (lo := 520) (mid := 528) (hi := 544)
  (fun n hlo hhi => selectedBlock_at c520.property hlo hhi)
  (joinChecks (lo := 528) (mid := 536) (hi := 544)
  (fun n hlo hhi => selectedBlock_at c528.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c536.property hlo hhi)))
  (joinChecks (lo := 544) (mid := 560) (hi := 576)
  (joinChecks (lo := 544) (mid := 552) (hi := 560)
  (fun n hlo hhi => selectedBlock_at c544.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c552.property hlo hhi))
  (joinChecks (lo := 560) (mid := 568) (hi := 576)
  (fun n hlo hhi => selectedBlock_at c560.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c568.property hlo hhi)))))
  (joinChecks (lo := 576) (mid := 632) (hi := 688)
  (joinChecks (lo := 576) (mid := 600) (hi := 632)
  (joinChecks (lo := 576) (mid := 584) (hi := 600)
  (fun n hlo hhi => selectedBlock_at c576.property hlo hhi)
  (joinChecks (lo := 584) (mid := 592) (hi := 600)
  (fun n hlo hhi => selectedBlock_at c584.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c592.property hlo hhi)))
  (joinChecks (lo := 600) (mid := 616) (hi := 632)
  (joinChecks (lo := 600) (mid := 608) (hi := 616)
  (fun n hlo hhi => selectedBlock_at c600.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c608.property hlo hhi))
  (joinChecks (lo := 616) (mid := 624) (hi := 632)
  (fun n hlo hhi => selectedBlock_at c616.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c624.property hlo hhi))))
  (joinChecks (lo := 632) (mid := 656) (hi := 688)
  (joinChecks (lo := 632) (mid := 640) (hi := 656)
  (fun n hlo hhi => selectedBlock_at c632.property hlo hhi)
  (joinChecks (lo := 640) (mid := 648) (hi := 656)
  (fun n hlo hhi => selectedBlock_at c640.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c648.property hlo hhi)))
  (joinChecks (lo := 656) (mid := 672) (hi := 688)
  (joinChecks (lo := 656) (mid := 664) (hi := 672)
  (fun n hlo hhi => selectedBlock_at c656.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c664.property hlo hhi))
  (joinChecks (lo := 672) (mid := 680) (hi := 688)
  (fun n hlo hhi => selectedBlock_at c672.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c680.property hlo hhi)))))))
  (joinChecks (lo := 688) (mid := 904) (hi := 1120)
  (joinChecks (lo := 688) (mid := 792) (hi := 904)
  (joinChecks (lo := 688) (mid := 736) (hi := 792)
  (joinChecks (lo := 688) (mid := 712) (hi := 736)
  (joinChecks (lo := 688) (mid := 696) (hi := 712)
  (fun n hlo hhi => selectedBlock_at c688.property hlo hhi)
  (joinChecks (lo := 696) (mid := 704) (hi := 712)
  (fun n hlo hhi => selectedBlock_at c696.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c704.property hlo hhi)))
  (joinChecks (lo := 712) (mid := 720) (hi := 736)
  (fun n hlo hhi => selectedBlock_at c712.property hlo hhi)
  (joinChecks (lo := 720) (mid := 728) (hi := 736)
  (fun n hlo hhi => selectedBlock_at c720.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c728.property hlo hhi))))
  (joinChecks (lo := 736) (mid := 760) (hi := 792)
  (joinChecks (lo := 736) (mid := 744) (hi := 760)
  (fun n hlo hhi => selectedBlock_at c736.property hlo hhi)
  (joinChecks (lo := 744) (mid := 752) (hi := 760)
  (fun n hlo hhi => selectedBlock_at c744.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c752.property hlo hhi)))
  (joinChecks (lo := 760) (mid := 776) (hi := 792)
  (joinChecks (lo := 760) (mid := 768) (hi := 776)
  (fun n hlo hhi => selectedBlock_at c760.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c768.property hlo hhi))
  (joinChecks (lo := 776) (mid := 784) (hi := 792)
  (fun n hlo hhi => selectedBlock_at c776.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c784.property hlo hhi)))))
  (joinChecks (lo := 792) (mid := 848) (hi := 904)
  (joinChecks (lo := 792) (mid := 816) (hi := 848)
  (joinChecks (lo := 792) (mid := 800) (hi := 816)
  (fun n hlo hhi => selectedBlock_at c792.property hlo hhi)
  (joinChecks (lo := 800) (mid := 808) (hi := 816)
  (fun n hlo hhi => selectedBlock_at c800.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c808.property hlo hhi)))
  (joinChecks (lo := 816) (mid := 832) (hi := 848)
  (joinChecks (lo := 816) (mid := 824) (hi := 832)
  (fun n hlo hhi => selectedBlock_at c816.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c824.property hlo hhi))
  (joinChecks (lo := 832) (mid := 840) (hi := 848)
  (fun n hlo hhi => selectedBlock_at c832.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c840.property hlo hhi))))
  (joinChecks (lo := 848) (mid := 872) (hi := 904)
  (joinChecks (lo := 848) (mid := 856) (hi := 872)
  (fun n hlo hhi => selectedBlock_at c848.property hlo hhi)
  (joinChecks (lo := 856) (mid := 864) (hi := 872)
  (fun n hlo hhi => selectedBlock_at c856.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c864.property hlo hhi)))
  (joinChecks (lo := 872) (mid := 888) (hi := 904)
  (joinChecks (lo := 872) (mid := 880) (hi := 888)
  (fun n hlo hhi => selectedBlock_at c872.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c880.property hlo hhi))
  (joinChecks (lo := 888) (mid := 896) (hi := 904)
  (fun n hlo hhi => selectedBlock_at c888.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c896.property hlo hhi))))))
  (joinChecks (lo := 904) (mid := 1008) (hi := 1120)
  (joinChecks (lo := 904) (mid := 952) (hi := 1008)
  (joinChecks (lo := 904) (mid := 928) (hi := 952)
  (joinChecks (lo := 904) (mid := 912) (hi := 928)
  (fun n hlo hhi => selectedBlock_at c904.property hlo hhi)
  (joinChecks (lo := 912) (mid := 920) (hi := 928)
  (fun n hlo hhi => selectedBlock_at c912.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c920.property hlo hhi)))
  (joinChecks (lo := 928) (mid := 936) (hi := 952)
  (fun n hlo hhi => selectedBlock_at c928.property hlo hhi)
  (joinChecks (lo := 936) (mid := 944) (hi := 952)
  (fun n hlo hhi => selectedBlock_at c936.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c944.property hlo hhi))))
  (joinChecks (lo := 952) (mid := 976) (hi := 1008)
  (joinChecks (lo := 952) (mid := 960) (hi := 976)
  (fun n hlo hhi => selectedBlock_at c952.property hlo hhi)
  (joinChecks (lo := 960) (mid := 968) (hi := 976)
  (fun n hlo hhi => selectedBlock_at c960.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c968.property hlo hhi)))
  (joinChecks (lo := 976) (mid := 992) (hi := 1008)
  (joinChecks (lo := 976) (mid := 984) (hi := 992)
  (fun n hlo hhi => selectedBlock_at c976.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c984.property hlo hhi))
  (joinChecks (lo := 992) (mid := 1000) (hi := 1008)
  (fun n hlo hhi => selectedBlock_at c992.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1000.property hlo hhi)))))
  (joinChecks (lo := 1008) (mid := 1064) (hi := 1120)
  (joinChecks (lo := 1008) (mid := 1032) (hi := 1064)
  (joinChecks (lo := 1008) (mid := 1016) (hi := 1032)
  (fun n hlo hhi => selectedBlock_at c1008.property hlo hhi)
  (joinChecks (lo := 1016) (mid := 1024) (hi := 1032)
  (fun n hlo hhi => selectedBlock_at c1016.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1024.property hlo hhi)))
  (joinChecks (lo := 1032) (mid := 1048) (hi := 1064)
  (joinChecks (lo := 1032) (mid := 1040) (hi := 1048)
  (fun n hlo hhi => selectedBlock_at c1032.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1040.property hlo hhi))
  (joinChecks (lo := 1048) (mid := 1056) (hi := 1064)
  (fun n hlo hhi => selectedBlock_at c1048.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1056.property hlo hhi))))
  (joinChecks (lo := 1064) (mid := 1088) (hi := 1120)
  (joinChecks (lo := 1064) (mid := 1072) (hi := 1088)
  (fun n hlo hhi => selectedBlock_at c1064.property hlo hhi)
  (joinChecks (lo := 1072) (mid := 1080) (hi := 1088)
  (fun n hlo hhi => selectedBlock_at c1072.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1080.property hlo hhi)))
  (joinChecks (lo := 1088) (mid := 1104) (hi := 1120)
  (joinChecks (lo := 1088) (mid := 1096) (hi := 1104)
  (fun n hlo hhi => selectedBlock_at c1088.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1096.property hlo hhi))
  (joinChecks (lo := 1104) (mid := 1112) (hi := 1120)
  (fun n hlo hhi => selectedBlock_at c1104.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1112.property hlo hhi))))))))
  (joinChecks (lo := 1120) (mid := 1552) (hi := 1984)
  (joinChecks (lo := 1120) (mid := 1336) (hi := 1552)
  (joinChecks (lo := 1120) (mid := 1224) (hi := 1336)
  (joinChecks (lo := 1120) (mid := 1168) (hi := 1224)
  (joinChecks (lo := 1120) (mid := 1144) (hi := 1168)
  (joinChecks (lo := 1120) (mid := 1128) (hi := 1144)
  (fun n hlo hhi => selectedBlock_at c1120.property hlo hhi)
  (joinChecks (lo := 1128) (mid := 1136) (hi := 1144)
  (fun n hlo hhi => selectedBlock_at c1128.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1136.property hlo hhi)))
  (joinChecks (lo := 1144) (mid := 1152) (hi := 1168)
  (fun n hlo hhi => selectedBlock_at c1144.property hlo hhi)
  (joinChecks (lo := 1152) (mid := 1160) (hi := 1168)
  (fun n hlo hhi => selectedBlock_at c1152.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1160.property hlo hhi))))
  (joinChecks (lo := 1168) (mid := 1192) (hi := 1224)
  (joinChecks (lo := 1168) (mid := 1176) (hi := 1192)
  (fun n hlo hhi => selectedBlock_at c1168.property hlo hhi)
  (joinChecks (lo := 1176) (mid := 1184) (hi := 1192)
  (fun n hlo hhi => selectedBlock_at c1176.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1184.property hlo hhi)))
  (joinChecks (lo := 1192) (mid := 1208) (hi := 1224)
  (joinChecks (lo := 1192) (mid := 1200) (hi := 1208)
  (fun n hlo hhi => selectedBlock_at c1192.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1200.property hlo hhi))
  (joinChecks (lo := 1208) (mid := 1216) (hi := 1224)
  (fun n hlo hhi => selectedBlock_at c1208.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1216.property hlo hhi)))))
  (joinChecks (lo := 1224) (mid := 1280) (hi := 1336)
  (joinChecks (lo := 1224) (mid := 1248) (hi := 1280)
  (joinChecks (lo := 1224) (mid := 1232) (hi := 1248)
  (fun n hlo hhi => selectedBlock_at c1224.property hlo hhi)
  (joinChecks (lo := 1232) (mid := 1240) (hi := 1248)
  (fun n hlo hhi => selectedBlock_at c1232.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1240.property hlo hhi)))
  (joinChecks (lo := 1248) (mid := 1264) (hi := 1280)
  (joinChecks (lo := 1248) (mid := 1256) (hi := 1264)
  (fun n hlo hhi => selectedBlock_at c1248.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1256.property hlo hhi))
  (joinChecks (lo := 1264) (mid := 1272) (hi := 1280)
  (fun n hlo hhi => selectedBlock_at c1264.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1272.property hlo hhi))))
  (joinChecks (lo := 1280) (mid := 1304) (hi := 1336)
  (joinChecks (lo := 1280) (mid := 1288) (hi := 1304)
  (fun n hlo hhi => selectedBlock_at c1280.property hlo hhi)
  (joinChecks (lo := 1288) (mid := 1296) (hi := 1304)
  (fun n hlo hhi => selectedBlock_at c1288.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1296.property hlo hhi)))
  (joinChecks (lo := 1304) (mid := 1320) (hi := 1336)
  (joinChecks (lo := 1304) (mid := 1312) (hi := 1320)
  (fun n hlo hhi => selectedBlock_at c1304.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1312.property hlo hhi))
  (joinChecks (lo := 1320) (mid := 1328) (hi := 1336)
  (fun n hlo hhi => selectedBlock_at c1320.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1328.property hlo hhi))))))
  (joinChecks (lo := 1336) (mid := 1440) (hi := 1552)
  (joinChecks (lo := 1336) (mid := 1384) (hi := 1440)
  (joinChecks (lo := 1336) (mid := 1360) (hi := 1384)
  (joinChecks (lo := 1336) (mid := 1344) (hi := 1360)
  (fun n hlo hhi => selectedBlock_at c1336.property hlo hhi)
  (joinChecks (lo := 1344) (mid := 1352) (hi := 1360)
  (fun n hlo hhi => selectedBlock_at c1344.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1352.property hlo hhi)))
  (joinChecks (lo := 1360) (mid := 1368) (hi := 1384)
  (fun n hlo hhi => selectedBlock_at c1360.property hlo hhi)
  (joinChecks (lo := 1368) (mid := 1376) (hi := 1384)
  (fun n hlo hhi => selectedBlock_at c1368.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1376.property hlo hhi))))
  (joinChecks (lo := 1384) (mid := 1408) (hi := 1440)
  (joinChecks (lo := 1384) (mid := 1392) (hi := 1408)
  (fun n hlo hhi => selectedBlock_at c1384.property hlo hhi)
  (joinChecks (lo := 1392) (mid := 1400) (hi := 1408)
  (fun n hlo hhi => selectedBlock_at c1392.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1400.property hlo hhi)))
  (joinChecks (lo := 1408) (mid := 1424) (hi := 1440)
  (joinChecks (lo := 1408) (mid := 1416) (hi := 1424)
  (fun n hlo hhi => selectedBlock_at c1408.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1416.property hlo hhi))
  (joinChecks (lo := 1424) (mid := 1432) (hi := 1440)
  (fun n hlo hhi => selectedBlock_at c1424.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1432.property hlo hhi)))))
  (joinChecks (lo := 1440) (mid := 1496) (hi := 1552)
  (joinChecks (lo := 1440) (mid := 1464) (hi := 1496)
  (joinChecks (lo := 1440) (mid := 1448) (hi := 1464)
  (fun n hlo hhi => selectedBlock_at c1440.property hlo hhi)
  (joinChecks (lo := 1448) (mid := 1456) (hi := 1464)
  (fun n hlo hhi => selectedBlock_at c1448.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1456.property hlo hhi)))
  (joinChecks (lo := 1464) (mid := 1480) (hi := 1496)
  (joinChecks (lo := 1464) (mid := 1472) (hi := 1480)
  (fun n hlo hhi => selectedBlock_at c1464.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1472.property hlo hhi))
  (joinChecks (lo := 1480) (mid := 1488) (hi := 1496)
  (fun n hlo hhi => selectedBlock_at c1480.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1488.property hlo hhi))))
  (joinChecks (lo := 1496) (mid := 1520) (hi := 1552)
  (joinChecks (lo := 1496) (mid := 1504) (hi := 1520)
  (fun n hlo hhi => selectedBlock_at c1496.property hlo hhi)
  (joinChecks (lo := 1504) (mid := 1512) (hi := 1520)
  (fun n hlo hhi => selectedBlock_at c1504.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1512.property hlo hhi)))
  (joinChecks (lo := 1520) (mid := 1536) (hi := 1552)
  (joinChecks (lo := 1520) (mid := 1528) (hi := 1536)
  (fun n hlo hhi => selectedBlock_at c1520.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1528.property hlo hhi))
  (joinChecks (lo := 1536) (mid := 1544) (hi := 1552)
  (fun n hlo hhi => selectedBlock_at c1536.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1544.property hlo hhi)))))))
  (joinChecks (lo := 1552) (mid := 1768) (hi := 1984)
  (joinChecks (lo := 1552) (mid := 1656) (hi := 1768)
  (joinChecks (lo := 1552) (mid := 1600) (hi := 1656)
  (joinChecks (lo := 1552) (mid := 1576) (hi := 1600)
  (joinChecks (lo := 1552) (mid := 1560) (hi := 1576)
  (fun n hlo hhi => selectedBlock_at c1552.property hlo hhi)
  (joinChecks (lo := 1560) (mid := 1568) (hi := 1576)
  (fun n hlo hhi => selectedBlock_at c1560.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1568.property hlo hhi)))
  (joinChecks (lo := 1576) (mid := 1584) (hi := 1600)
  (fun n hlo hhi => selectedBlock_at c1576.property hlo hhi)
  (joinChecks (lo := 1584) (mid := 1592) (hi := 1600)
  (fun n hlo hhi => selectedBlock_at c1584.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1592.property hlo hhi))))
  (joinChecks (lo := 1600) (mid := 1624) (hi := 1656)
  (joinChecks (lo := 1600) (mid := 1608) (hi := 1624)
  (fun n hlo hhi => selectedBlock_at c1600.property hlo hhi)
  (joinChecks (lo := 1608) (mid := 1616) (hi := 1624)
  (fun n hlo hhi => selectedBlock_at c1608.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1616.property hlo hhi)))
  (joinChecks (lo := 1624) (mid := 1640) (hi := 1656)
  (joinChecks (lo := 1624) (mid := 1632) (hi := 1640)
  (fun n hlo hhi => selectedBlock_at c1624.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1632.property hlo hhi))
  (joinChecks (lo := 1640) (mid := 1648) (hi := 1656)
  (fun n hlo hhi => selectedBlock_at c1640.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1648.property hlo hhi)))))
  (joinChecks (lo := 1656) (mid := 1712) (hi := 1768)
  (joinChecks (lo := 1656) (mid := 1680) (hi := 1712)
  (joinChecks (lo := 1656) (mid := 1664) (hi := 1680)
  (fun n hlo hhi => selectedBlock_at c1656.property hlo hhi)
  (joinChecks (lo := 1664) (mid := 1672) (hi := 1680)
  (fun n hlo hhi => selectedBlock_at c1664.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1672.property hlo hhi)))
  (joinChecks (lo := 1680) (mid := 1696) (hi := 1712)
  (joinChecks (lo := 1680) (mid := 1688) (hi := 1696)
  (fun n hlo hhi => selectedBlock_at c1680.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1688.property hlo hhi))
  (joinChecks (lo := 1696) (mid := 1704) (hi := 1712)
  (fun n hlo hhi => selectedBlock_at c1696.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1704.property hlo hhi))))
  (joinChecks (lo := 1712) (mid := 1736) (hi := 1768)
  (joinChecks (lo := 1712) (mid := 1720) (hi := 1736)
  (fun n hlo hhi => selectedBlock_at c1712.property hlo hhi)
  (joinChecks (lo := 1720) (mid := 1728) (hi := 1736)
  (fun n hlo hhi => selectedBlock_at c1720.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1728.property hlo hhi)))
  (joinChecks (lo := 1736) (mid := 1752) (hi := 1768)
  (joinChecks (lo := 1736) (mid := 1744) (hi := 1752)
  (fun n hlo hhi => selectedBlock_at c1736.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1744.property hlo hhi))
  (joinChecks (lo := 1752) (mid := 1760) (hi := 1768)
  (fun n hlo hhi => selectedBlock_at c1752.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1760.property hlo hhi))))))
  (joinChecks (lo := 1768) (mid := 1872) (hi := 1984)
  (joinChecks (lo := 1768) (mid := 1816) (hi := 1872)
  (joinChecks (lo := 1768) (mid := 1792) (hi := 1816)
  (joinChecks (lo := 1768) (mid := 1776) (hi := 1792)
  (fun n hlo hhi => selectedBlock_at c1768.property hlo hhi)
  (joinChecks (lo := 1776) (mid := 1784) (hi := 1792)
  (fun n hlo hhi => selectedBlock_at c1776.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1784.property hlo hhi)))
  (joinChecks (lo := 1792) (mid := 1800) (hi := 1816)
  (fun n hlo hhi => selectedBlock_at c1792.property hlo hhi)
  (joinChecks (lo := 1800) (mid := 1808) (hi := 1816)
  (fun n hlo hhi => selectedBlock_at c1800.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1808.property hlo hhi))))
  (joinChecks (lo := 1816) (mid := 1840) (hi := 1872)
  (joinChecks (lo := 1816) (mid := 1824) (hi := 1840)
  (fun n hlo hhi => selectedBlock_at c1816.property hlo hhi)
  (joinChecks (lo := 1824) (mid := 1832) (hi := 1840)
  (fun n hlo hhi => selectedBlock_at c1824.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1832.property hlo hhi)))
  (joinChecks (lo := 1840) (mid := 1856) (hi := 1872)
  (joinChecks (lo := 1840) (mid := 1848) (hi := 1856)
  (fun n hlo hhi => selectedBlock_at c1840.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1848.property hlo hhi))
  (joinChecks (lo := 1856) (mid := 1864) (hi := 1872)
  (fun n hlo hhi => selectedBlock_at c1856.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1864.property hlo hhi)))))
  (joinChecks (lo := 1872) (mid := 1928) (hi := 1984)
  (joinChecks (lo := 1872) (mid := 1896) (hi := 1928)
  (joinChecks (lo := 1872) (mid := 1880) (hi := 1896)
  (fun n hlo hhi => selectedBlock_at c1872.property hlo hhi)
  (joinChecks (lo := 1880) (mid := 1888) (hi := 1896)
  (fun n hlo hhi => selectedBlock_at c1880.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1888.property hlo hhi)))
  (joinChecks (lo := 1896) (mid := 1912) (hi := 1928)
  (joinChecks (lo := 1896) (mid := 1904) (hi := 1912)
  (fun n hlo hhi => selectedBlock_at c1896.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1904.property hlo hhi))
  (joinChecks (lo := 1912) (mid := 1920) (hi := 1928)
  (fun n hlo hhi => selectedBlock_at c1912.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1920.property hlo hhi))))
  (joinChecks (lo := 1928) (mid := 1952) (hi := 1984)
  (joinChecks (lo := 1928) (mid := 1936) (hi := 1952)
  (fun n hlo hhi => selectedBlock_at c1928.property hlo hhi)
  (joinChecks (lo := 1936) (mid := 1944) (hi := 1952)
  (fun n hlo hhi => selectedBlock_at c1936.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1944.property hlo hhi)))
  (joinChecks (lo := 1952) (mid := 1968) (hi := 1984)
  (joinChecks (lo := 1952) (mid := 1960) (hi := 1968)
  (fun n hlo hhi => selectedBlock_at c1952.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1960.property hlo hhi))
  (joinChecks (lo := 1968) (mid := 1976) (hi := 1984)
  (fun n hlo hhi => selectedBlock_at c1968.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c1976.property hlo hhi)))))))))
  (joinChecks (lo := 1984) (mid := 2848) (hi := 3708)
  (joinChecks (lo := 1984) (mid := 2416) (hi := 2848)
  (joinChecks (lo := 1984) (mid := 2200) (hi := 2416)
  (joinChecks (lo := 1984) (mid := 2088) (hi := 2200)
  (joinChecks (lo := 1984) (mid := 2032) (hi := 2088)
  (joinChecks (lo := 1984) (mid := 2008) (hi := 2032)
  (joinChecks (lo := 1984) (mid := 1992) (hi := 2008)
  (fun n hlo hhi => selectedBlock_at c1984.property hlo hhi)
  (joinChecks (lo := 1992) (mid := 2000) (hi := 2008)
  (fun n hlo hhi => selectedBlock_at c1992.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2000.property hlo hhi)))
  (joinChecks (lo := 2008) (mid := 2016) (hi := 2032)
  (fun n hlo hhi => selectedBlock_at c2008.property hlo hhi)
  (joinChecks (lo := 2016) (mid := 2024) (hi := 2032)
  (fun n hlo hhi => selectedBlock_at c2016.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2024.property hlo hhi))))
  (joinChecks (lo := 2032) (mid := 2056) (hi := 2088)
  (joinChecks (lo := 2032) (mid := 2040) (hi := 2056)
  (fun n hlo hhi => selectedBlock_at c2032.property hlo hhi)
  (joinChecks (lo := 2040) (mid := 2048) (hi := 2056)
  (fun n hlo hhi => selectedBlock_at c2040.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2048.property hlo hhi)))
  (joinChecks (lo := 2056) (mid := 2072) (hi := 2088)
  (joinChecks (lo := 2056) (mid := 2064) (hi := 2072)
  (fun n hlo hhi => selectedBlock_at c2056.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2064.property hlo hhi))
  (joinChecks (lo := 2072) (mid := 2080) (hi := 2088)
  (fun n hlo hhi => selectedBlock_at c2072.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2080.property hlo hhi)))))
  (joinChecks (lo := 2088) (mid := 2144) (hi := 2200)
  (joinChecks (lo := 2088) (mid := 2112) (hi := 2144)
  (joinChecks (lo := 2088) (mid := 2096) (hi := 2112)
  (fun n hlo hhi => selectedBlock_at c2088.property hlo hhi)
  (joinChecks (lo := 2096) (mid := 2104) (hi := 2112)
  (fun n hlo hhi => selectedBlock_at c2096.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2104.property hlo hhi)))
  (joinChecks (lo := 2112) (mid := 2128) (hi := 2144)
  (joinChecks (lo := 2112) (mid := 2120) (hi := 2128)
  (fun n hlo hhi => selectedBlock_at c2112.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2120.property hlo hhi))
  (joinChecks (lo := 2128) (mid := 2136) (hi := 2144)
  (fun n hlo hhi => selectedBlock_at c2128.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2136.property hlo hhi))))
  (joinChecks (lo := 2144) (mid := 2168) (hi := 2200)
  (joinChecks (lo := 2144) (mid := 2152) (hi := 2168)
  (fun n hlo hhi => selectedBlock_at c2144.property hlo hhi)
  (joinChecks (lo := 2152) (mid := 2160) (hi := 2168)
  (fun n hlo hhi => selectedBlock_at c2152.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2160.property hlo hhi)))
  (joinChecks (lo := 2168) (mid := 2184) (hi := 2200)
  (joinChecks (lo := 2168) (mid := 2176) (hi := 2184)
  (fun n hlo hhi => selectedBlock_at c2168.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2176.property hlo hhi))
  (joinChecks (lo := 2184) (mid := 2192) (hi := 2200)
  (fun n hlo hhi => selectedBlock_at c2184.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2192.property hlo hhi))))))
  (joinChecks (lo := 2200) (mid := 2304) (hi := 2416)
  (joinChecks (lo := 2200) (mid := 2248) (hi := 2304)
  (joinChecks (lo := 2200) (mid := 2224) (hi := 2248)
  (joinChecks (lo := 2200) (mid := 2208) (hi := 2224)
  (fun n hlo hhi => selectedBlock_at c2200.property hlo hhi)
  (joinChecks (lo := 2208) (mid := 2216) (hi := 2224)
  (fun n hlo hhi => selectedBlock_at c2208.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2216.property hlo hhi)))
  (joinChecks (lo := 2224) (mid := 2232) (hi := 2248)
  (fun n hlo hhi => selectedBlock_at c2224.property hlo hhi)
  (joinChecks (lo := 2232) (mid := 2240) (hi := 2248)
  (fun n hlo hhi => selectedBlock_at c2232.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2240.property hlo hhi))))
  (joinChecks (lo := 2248) (mid := 2272) (hi := 2304)
  (joinChecks (lo := 2248) (mid := 2256) (hi := 2272)
  (fun n hlo hhi => selectedBlock_at c2248.property hlo hhi)
  (joinChecks (lo := 2256) (mid := 2264) (hi := 2272)
  (fun n hlo hhi => selectedBlock_at c2256.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2264.property hlo hhi)))
  (joinChecks (lo := 2272) (mid := 2288) (hi := 2304)
  (joinChecks (lo := 2272) (mid := 2280) (hi := 2288)
  (fun n hlo hhi => selectedBlock_at c2272.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2280.property hlo hhi))
  (joinChecks (lo := 2288) (mid := 2296) (hi := 2304)
  (fun n hlo hhi => selectedBlock_at c2288.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2296.property hlo hhi)))))
  (joinChecks (lo := 2304) (mid := 2360) (hi := 2416)
  (joinChecks (lo := 2304) (mid := 2328) (hi := 2360)
  (joinChecks (lo := 2304) (mid := 2312) (hi := 2328)
  (fun n hlo hhi => selectedBlock_at c2304.property hlo hhi)
  (joinChecks (lo := 2312) (mid := 2320) (hi := 2328)
  (fun n hlo hhi => selectedBlock_at c2312.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2320.property hlo hhi)))
  (joinChecks (lo := 2328) (mid := 2344) (hi := 2360)
  (joinChecks (lo := 2328) (mid := 2336) (hi := 2344)
  (fun n hlo hhi => selectedBlock_at c2328.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2336.property hlo hhi))
  (joinChecks (lo := 2344) (mid := 2352) (hi := 2360)
  (fun n hlo hhi => selectedBlock_at c2344.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2352.property hlo hhi))))
  (joinChecks (lo := 2360) (mid := 2384) (hi := 2416)
  (joinChecks (lo := 2360) (mid := 2368) (hi := 2384)
  (fun n hlo hhi => selectedBlock_at c2360.property hlo hhi)
  (joinChecks (lo := 2368) (mid := 2376) (hi := 2384)
  (fun n hlo hhi => selectedBlock_at c2368.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2376.property hlo hhi)))
  (joinChecks (lo := 2384) (mid := 2400) (hi := 2416)
  (joinChecks (lo := 2384) (mid := 2392) (hi := 2400)
  (fun n hlo hhi => selectedBlock_at c2384.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2392.property hlo hhi))
  (joinChecks (lo := 2400) (mid := 2408) (hi := 2416)
  (fun n hlo hhi => selectedBlock_at c2400.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2408.property hlo hhi)))))))
  (joinChecks (lo := 2416) (mid := 2632) (hi := 2848)
  (joinChecks (lo := 2416) (mid := 2520) (hi := 2632)
  (joinChecks (lo := 2416) (mid := 2464) (hi := 2520)
  (joinChecks (lo := 2416) (mid := 2440) (hi := 2464)
  (joinChecks (lo := 2416) (mid := 2424) (hi := 2440)
  (fun n hlo hhi => selectedBlock_at c2416.property hlo hhi)
  (joinChecks (lo := 2424) (mid := 2432) (hi := 2440)
  (fun n hlo hhi => selectedBlock_at c2424.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2432.property hlo hhi)))
  (joinChecks (lo := 2440) (mid := 2448) (hi := 2464)
  (fun n hlo hhi => selectedBlock_at c2440.property hlo hhi)
  (joinChecks (lo := 2448) (mid := 2456) (hi := 2464)
  (fun n hlo hhi => selectedBlock_at c2448.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2456.property hlo hhi))))
  (joinChecks (lo := 2464) (mid := 2488) (hi := 2520)
  (joinChecks (lo := 2464) (mid := 2472) (hi := 2488)
  (fun n hlo hhi => selectedBlock_at c2464.property hlo hhi)
  (joinChecks (lo := 2472) (mid := 2480) (hi := 2488)
  (fun n hlo hhi => selectedBlock_at c2472.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2480.property hlo hhi)))
  (joinChecks (lo := 2488) (mid := 2504) (hi := 2520)
  (joinChecks (lo := 2488) (mid := 2496) (hi := 2504)
  (fun n hlo hhi => selectedBlock_at c2488.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2496.property hlo hhi))
  (joinChecks (lo := 2504) (mid := 2512) (hi := 2520)
  (fun n hlo hhi => selectedBlock_at c2504.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2512.property hlo hhi)))))
  (joinChecks (lo := 2520) (mid := 2576) (hi := 2632)
  (joinChecks (lo := 2520) (mid := 2544) (hi := 2576)
  (joinChecks (lo := 2520) (mid := 2528) (hi := 2544)
  (fun n hlo hhi => selectedBlock_at c2520.property hlo hhi)
  (joinChecks (lo := 2528) (mid := 2536) (hi := 2544)
  (fun n hlo hhi => selectedBlock_at c2528.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2536.property hlo hhi)))
  (joinChecks (lo := 2544) (mid := 2560) (hi := 2576)
  (joinChecks (lo := 2544) (mid := 2552) (hi := 2560)
  (fun n hlo hhi => selectedBlock_at c2544.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2552.property hlo hhi))
  (joinChecks (lo := 2560) (mid := 2568) (hi := 2576)
  (fun n hlo hhi => selectedBlock_at c2560.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2568.property hlo hhi))))
  (joinChecks (lo := 2576) (mid := 2600) (hi := 2632)
  (joinChecks (lo := 2576) (mid := 2584) (hi := 2600)
  (fun n hlo hhi => selectedBlock_at c2576.property hlo hhi)
  (joinChecks (lo := 2584) (mid := 2592) (hi := 2600)
  (fun n hlo hhi => selectedBlock_at c2584.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2592.property hlo hhi)))
  (joinChecks (lo := 2600) (mid := 2616) (hi := 2632)
  (joinChecks (lo := 2600) (mid := 2608) (hi := 2616)
  (fun n hlo hhi => selectedBlock_at c2600.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2608.property hlo hhi))
  (joinChecks (lo := 2616) (mid := 2624) (hi := 2632)
  (fun n hlo hhi => selectedBlock_at c2616.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2624.property hlo hhi))))))
  (joinChecks (lo := 2632) (mid := 2736) (hi := 2848)
  (joinChecks (lo := 2632) (mid := 2680) (hi := 2736)
  (joinChecks (lo := 2632) (mid := 2656) (hi := 2680)
  (joinChecks (lo := 2632) (mid := 2640) (hi := 2656)
  (fun n hlo hhi => selectedBlock_at c2632.property hlo hhi)
  (joinChecks (lo := 2640) (mid := 2648) (hi := 2656)
  (fun n hlo hhi => selectedBlock_at c2640.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2648.property hlo hhi)))
  (joinChecks (lo := 2656) (mid := 2664) (hi := 2680)
  (fun n hlo hhi => selectedBlock_at c2656.property hlo hhi)
  (joinChecks (lo := 2664) (mid := 2672) (hi := 2680)
  (fun n hlo hhi => selectedBlock_at c2664.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2672.property hlo hhi))))
  (joinChecks (lo := 2680) (mid := 2704) (hi := 2736)
  (joinChecks (lo := 2680) (mid := 2688) (hi := 2704)
  (fun n hlo hhi => selectedBlock_at c2680.property hlo hhi)
  (joinChecks (lo := 2688) (mid := 2696) (hi := 2704)
  (fun n hlo hhi => selectedBlock_at c2688.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2696.property hlo hhi)))
  (joinChecks (lo := 2704) (mid := 2720) (hi := 2736)
  (joinChecks (lo := 2704) (mid := 2712) (hi := 2720)
  (fun n hlo hhi => selectedBlock_at c2704.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2712.property hlo hhi))
  (joinChecks (lo := 2720) (mid := 2728) (hi := 2736)
  (fun n hlo hhi => selectedBlock_at c2720.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2728.property hlo hhi)))))
  (joinChecks (lo := 2736) (mid := 2792) (hi := 2848)
  (joinChecks (lo := 2736) (mid := 2760) (hi := 2792)
  (joinChecks (lo := 2736) (mid := 2744) (hi := 2760)
  (fun n hlo hhi => selectedBlock_at c2736.property hlo hhi)
  (joinChecks (lo := 2744) (mid := 2752) (hi := 2760)
  (fun n hlo hhi => selectedBlock_at c2744.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2752.property hlo hhi)))
  (joinChecks (lo := 2760) (mid := 2776) (hi := 2792)
  (joinChecks (lo := 2760) (mid := 2768) (hi := 2776)
  (fun n hlo hhi => selectedBlock_at c2760.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2768.property hlo hhi))
  (joinChecks (lo := 2776) (mid := 2784) (hi := 2792)
  (fun n hlo hhi => selectedBlock_at c2776.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2784.property hlo hhi))))
  (joinChecks (lo := 2792) (mid := 2816) (hi := 2848)
  (joinChecks (lo := 2792) (mid := 2800) (hi := 2816)
  (fun n hlo hhi => selectedBlock_at c2792.property hlo hhi)
  (joinChecks (lo := 2800) (mid := 2808) (hi := 2816)
  (fun n hlo hhi => selectedBlock_at c2800.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2808.property hlo hhi)))
  (joinChecks (lo := 2816) (mid := 2832) (hi := 2848)
  (joinChecks (lo := 2816) (mid := 2824) (hi := 2832)
  (fun n hlo hhi => selectedBlock_at c2816.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2824.property hlo hhi))
  (joinChecks (lo := 2832) (mid := 2840) (hi := 2848)
  (fun n hlo hhi => selectedBlock_at c2832.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2840.property hlo hhi))))))))
  (joinChecks (lo := 2848) (mid := 3280) (hi := 3708)
  (joinChecks (lo := 2848) (mid := 3064) (hi := 3280)
  (joinChecks (lo := 2848) (mid := 2952) (hi := 3064)
  (joinChecks (lo := 2848) (mid := 2896) (hi := 2952)
  (joinChecks (lo := 2848) (mid := 2872) (hi := 2896)
  (joinChecks (lo := 2848) (mid := 2856) (hi := 2872)
  (fun n hlo hhi => selectedBlock_at c2848.property hlo hhi)
  (joinChecks (lo := 2856) (mid := 2864) (hi := 2872)
  (fun n hlo hhi => selectedBlock_at c2856.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2864.property hlo hhi)))
  (joinChecks (lo := 2872) (mid := 2880) (hi := 2896)
  (fun n hlo hhi => selectedBlock_at c2872.property hlo hhi)
  (joinChecks (lo := 2880) (mid := 2888) (hi := 2896)
  (fun n hlo hhi => selectedBlock_at c2880.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2888.property hlo hhi))))
  (joinChecks (lo := 2896) (mid := 2920) (hi := 2952)
  (joinChecks (lo := 2896) (mid := 2904) (hi := 2920)
  (fun n hlo hhi => selectedBlock_at c2896.property hlo hhi)
  (joinChecks (lo := 2904) (mid := 2912) (hi := 2920)
  (fun n hlo hhi => selectedBlock_at c2904.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2912.property hlo hhi)))
  (joinChecks (lo := 2920) (mid := 2936) (hi := 2952)
  (joinChecks (lo := 2920) (mid := 2928) (hi := 2936)
  (fun n hlo hhi => selectedBlock_at c2920.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2928.property hlo hhi))
  (joinChecks (lo := 2936) (mid := 2944) (hi := 2952)
  (fun n hlo hhi => selectedBlock_at c2936.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2944.property hlo hhi)))))
  (joinChecks (lo := 2952) (mid := 3008) (hi := 3064)
  (joinChecks (lo := 2952) (mid := 2976) (hi := 3008)
  (joinChecks (lo := 2952) (mid := 2960) (hi := 2976)
  (fun n hlo hhi => selectedBlock_at c2952.property hlo hhi)
  (joinChecks (lo := 2960) (mid := 2968) (hi := 2976)
  (fun n hlo hhi => selectedBlock_at c2960.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2968.property hlo hhi)))
  (joinChecks (lo := 2976) (mid := 2992) (hi := 3008)
  (joinChecks (lo := 2976) (mid := 2984) (hi := 2992)
  (fun n hlo hhi => selectedBlock_at c2976.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c2984.property hlo hhi))
  (joinChecks (lo := 2992) (mid := 3000) (hi := 3008)
  (fun n hlo hhi => selectedBlock_at c2992.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3000.property hlo hhi))))
  (joinChecks (lo := 3008) (mid := 3032) (hi := 3064)
  (joinChecks (lo := 3008) (mid := 3016) (hi := 3032)
  (fun n hlo hhi => selectedBlock_at c3008.property hlo hhi)
  (joinChecks (lo := 3016) (mid := 3024) (hi := 3032)
  (fun n hlo hhi => selectedBlock_at c3016.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3024.property hlo hhi)))
  (joinChecks (lo := 3032) (mid := 3048) (hi := 3064)
  (joinChecks (lo := 3032) (mid := 3040) (hi := 3048)
  (fun n hlo hhi => selectedBlock_at c3032.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3040.property hlo hhi))
  (joinChecks (lo := 3048) (mid := 3056) (hi := 3064)
  (fun n hlo hhi => selectedBlock_at c3048.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3056.property hlo hhi))))))
  (joinChecks (lo := 3064) (mid := 3168) (hi := 3280)
  (joinChecks (lo := 3064) (mid := 3112) (hi := 3168)
  (joinChecks (lo := 3064) (mid := 3088) (hi := 3112)
  (joinChecks (lo := 3064) (mid := 3072) (hi := 3088)
  (fun n hlo hhi => selectedBlock_at c3064.property hlo hhi)
  (joinChecks (lo := 3072) (mid := 3080) (hi := 3088)
  (fun n hlo hhi => selectedBlock_at c3072.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3080.property hlo hhi)))
  (joinChecks (lo := 3088) (mid := 3096) (hi := 3112)
  (fun n hlo hhi => selectedBlock_at c3088.property hlo hhi)
  (joinChecks (lo := 3096) (mid := 3104) (hi := 3112)
  (fun n hlo hhi => selectedBlock_at c3096.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3104.property hlo hhi))))
  (joinChecks (lo := 3112) (mid := 3136) (hi := 3168)
  (joinChecks (lo := 3112) (mid := 3120) (hi := 3136)
  (fun n hlo hhi => selectedBlock_at c3112.property hlo hhi)
  (joinChecks (lo := 3120) (mid := 3128) (hi := 3136)
  (fun n hlo hhi => selectedBlock_at c3120.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3128.property hlo hhi)))
  (joinChecks (lo := 3136) (mid := 3152) (hi := 3168)
  (joinChecks (lo := 3136) (mid := 3144) (hi := 3152)
  (fun n hlo hhi => selectedBlock_at c3136.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3144.property hlo hhi))
  (joinChecks (lo := 3152) (mid := 3160) (hi := 3168)
  (fun n hlo hhi => selectedBlock_at c3152.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3160.property hlo hhi)))))
  (joinChecks (lo := 3168) (mid := 3224) (hi := 3280)
  (joinChecks (lo := 3168) (mid := 3192) (hi := 3224)
  (joinChecks (lo := 3168) (mid := 3176) (hi := 3192)
  (fun n hlo hhi => selectedBlock_at c3168.property hlo hhi)
  (joinChecks (lo := 3176) (mid := 3184) (hi := 3192)
  (fun n hlo hhi => selectedBlock_at c3176.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3184.property hlo hhi)))
  (joinChecks (lo := 3192) (mid := 3208) (hi := 3224)
  (joinChecks (lo := 3192) (mid := 3200) (hi := 3208)
  (fun n hlo hhi => selectedBlock_at c3192.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3200.property hlo hhi))
  (joinChecks (lo := 3208) (mid := 3216) (hi := 3224)
  (fun n hlo hhi => selectedBlock_at c3208.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3216.property hlo hhi))))
  (joinChecks (lo := 3224) (mid := 3248) (hi := 3280)
  (joinChecks (lo := 3224) (mid := 3232) (hi := 3248)
  (fun n hlo hhi => selectedBlock_at c3224.property hlo hhi)
  (joinChecks (lo := 3232) (mid := 3240) (hi := 3248)
  (fun n hlo hhi => selectedBlock_at c3232.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3240.property hlo hhi)))
  (joinChecks (lo := 3248) (mid := 3264) (hi := 3280)
  (joinChecks (lo := 3248) (mid := 3256) (hi := 3264)
  (fun n hlo hhi => selectedBlock_at c3248.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3256.property hlo hhi))
  (joinChecks (lo := 3264) (mid := 3272) (hi := 3280)
  (fun n hlo hhi => selectedBlock_at c3264.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3272.property hlo hhi)))))))
  (joinChecks (lo := 3280) (mid := 3496) (hi := 3708)
  (joinChecks (lo := 3280) (mid := 3384) (hi := 3496)
  (joinChecks (lo := 3280) (mid := 3328) (hi := 3384)
  (joinChecks (lo := 3280) (mid := 3304) (hi := 3328)
  (joinChecks (lo := 3280) (mid := 3288) (hi := 3304)
  (fun n hlo hhi => selectedBlock_at c3280.property hlo hhi)
  (joinChecks (lo := 3288) (mid := 3296) (hi := 3304)
  (fun n hlo hhi => selectedBlock_at c3288.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3296.property hlo hhi)))
  (joinChecks (lo := 3304) (mid := 3312) (hi := 3328)
  (fun n hlo hhi => selectedBlock_at c3304.property hlo hhi)
  (joinChecks (lo := 3312) (mid := 3320) (hi := 3328)
  (fun n hlo hhi => selectedBlock_at c3312.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3320.property hlo hhi))))
  (joinChecks (lo := 3328) (mid := 3352) (hi := 3384)
  (joinChecks (lo := 3328) (mid := 3336) (hi := 3352)
  (fun n hlo hhi => selectedBlock_at c3328.property hlo hhi)
  (joinChecks (lo := 3336) (mid := 3344) (hi := 3352)
  (fun n hlo hhi => selectedBlock_at c3336.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3344.property hlo hhi)))
  (joinChecks (lo := 3352) (mid := 3368) (hi := 3384)
  (joinChecks (lo := 3352) (mid := 3360) (hi := 3368)
  (fun n hlo hhi => selectedBlock_at c3352.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3360.property hlo hhi))
  (joinChecks (lo := 3368) (mid := 3376) (hi := 3384)
  (fun n hlo hhi => selectedBlock_at c3368.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3376.property hlo hhi)))))
  (joinChecks (lo := 3384) (mid := 3440) (hi := 3496)
  (joinChecks (lo := 3384) (mid := 3408) (hi := 3440)
  (joinChecks (lo := 3384) (mid := 3392) (hi := 3408)
  (fun n hlo hhi => selectedBlock_at c3384.property hlo hhi)
  (joinChecks (lo := 3392) (mid := 3400) (hi := 3408)
  (fun n hlo hhi => selectedBlock_at c3392.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3400.property hlo hhi)))
  (joinChecks (lo := 3408) (mid := 3424) (hi := 3440)
  (joinChecks (lo := 3408) (mid := 3416) (hi := 3424)
  (fun n hlo hhi => selectedBlock_at c3408.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3416.property hlo hhi))
  (joinChecks (lo := 3424) (mid := 3432) (hi := 3440)
  (fun n hlo hhi => selectedBlock_at c3424.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3432.property hlo hhi))))
  (joinChecks (lo := 3440) (mid := 3464) (hi := 3496)
  (joinChecks (lo := 3440) (mid := 3448) (hi := 3464)
  (fun n hlo hhi => selectedBlock_at c3440.property hlo hhi)
  (joinChecks (lo := 3448) (mid := 3456) (hi := 3464)
  (fun n hlo hhi => selectedBlock_at c3448.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3456.property hlo hhi)))
  (joinChecks (lo := 3464) (mid := 3480) (hi := 3496)
  (joinChecks (lo := 3464) (mid := 3472) (hi := 3480)
  (fun n hlo hhi => selectedBlock_at c3464.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3472.property hlo hhi))
  (joinChecks (lo := 3480) (mid := 3488) (hi := 3496)
  (fun n hlo hhi => selectedBlock_at c3480.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3488.property hlo hhi))))))
  (joinChecks (lo := 3496) (mid := 3600) (hi := 3708)
  (joinChecks (lo := 3496) (mid := 3544) (hi := 3600)
  (joinChecks (lo := 3496) (mid := 3520) (hi := 3544)
  (joinChecks (lo := 3496) (mid := 3504) (hi := 3520)
  (fun n hlo hhi => selectedBlock_at c3496.property hlo hhi)
  (joinChecks (lo := 3504) (mid := 3512) (hi := 3520)
  (fun n hlo hhi => selectedBlock_at c3504.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3512.property hlo hhi)))
  (joinChecks (lo := 3520) (mid := 3528) (hi := 3544)
  (fun n hlo hhi => selectedBlock_at c3520.property hlo hhi)
  (joinChecks (lo := 3528) (mid := 3536) (hi := 3544)
  (fun n hlo hhi => selectedBlock_at c3528.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3536.property hlo hhi))))
  (joinChecks (lo := 3544) (mid := 3568) (hi := 3600)
  (joinChecks (lo := 3544) (mid := 3552) (hi := 3568)
  (fun n hlo hhi => selectedBlock_at c3544.property hlo hhi)
  (joinChecks (lo := 3552) (mid := 3560) (hi := 3568)
  (fun n hlo hhi => selectedBlock_at c3552.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3560.property hlo hhi)))
  (joinChecks (lo := 3568) (mid := 3584) (hi := 3600)
  (joinChecks (lo := 3568) (mid := 3576) (hi := 3584)
  (fun n hlo hhi => selectedBlock_at c3568.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3576.property hlo hhi))
  (joinChecks (lo := 3584) (mid := 3592) (hi := 3600)
  (fun n hlo hhi => selectedBlock_at c3584.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3592.property hlo hhi)))))
  (joinChecks (lo := 3600) (mid := 3656) (hi := 3708)
  (joinChecks (lo := 3600) (mid := 3624) (hi := 3656)
  (joinChecks (lo := 3600) (mid := 3608) (hi := 3624)
  (fun n hlo hhi => selectedBlock_at c3600.property hlo hhi)
  (joinChecks (lo := 3608) (mid := 3616) (hi := 3624)
  (fun n hlo hhi => selectedBlock_at c3608.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3616.property hlo hhi)))
  (joinChecks (lo := 3624) (mid := 3640) (hi := 3656)
  (joinChecks (lo := 3624) (mid := 3632) (hi := 3640)
  (fun n hlo hhi => selectedBlock_at c3624.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3632.property hlo hhi))
  (joinChecks (lo := 3640) (mid := 3648) (hi := 3656)
  (fun n hlo hhi => selectedBlock_at c3640.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3648.property hlo hhi))))
  (joinChecks (lo := 3656) (mid := 3680) (hi := 3708)
  (joinChecks (lo := 3656) (mid := 3664) (hi := 3680)
  (fun n hlo hhi => selectedBlock_at c3656.property hlo hhi)
  (joinChecks (lo := 3664) (mid := 3672) (hi := 3680)
  (fun n hlo hhi => selectedBlock_at c3664.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3672.property hlo hhi)))
  (joinChecks (lo := 3680) (mid := 3696) (hi := 3708)
  (joinChecks (lo := 3680) (mid := 3688) (hi := 3696)
  (fun n hlo hhi => selectedBlock_at c3680.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3688.property hlo hhi))
  (joinChecks (lo := 3696) (mid := 3704) (hi := 3708)
  (fun n hlo hhi => selectedBlock_at c3696.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3704.property hlo hhi))))))))))

end UltraScoutPenta.Coprime

theorem OMA.solution : OMA.R_oeis_a344146_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro n hlo hhi heven
  have hrow := UltraScoutPenta.Coprime.verifiedRows n (by omega) (by omega)
  have hmem := UltraScoutPenta.Coprime.selected_schedule_member heven
  have h := UltraScoutPenta.Coprime.selectedRow_sound (n := n) (j := n / 2)
    UltraScoutPenta.Coprime.Twofold.dil2_4096_bit UltraScoutPenta.Coprime.dil4_4096_bit (by omega) (by omega) (by omega) hrow hmem
  exact h
