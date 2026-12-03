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
private def c3708 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 3708
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3716 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 3716
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3724 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 3724
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3732 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 3732
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3740 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 3740
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3748 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 3748
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3756 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 3756
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3764 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 3764
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3772 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 3772
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3780 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 3780
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3788 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 3788
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3796 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 3796
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3804 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 3804
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3812 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 3812
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3820 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 3820
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3828 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 3828
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3836 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 3836
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3844 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 3844
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3852 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 3852
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3860 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 3860
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3868 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 3868
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3876 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 3876
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3884 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 3884
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3892 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 3892
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3900 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 3900
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3908 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 3908
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3916 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 3916
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3924 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 3924
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3932 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 3932
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3940 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 3940
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3948 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 3948
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3956 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 3956
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3964 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 3964
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3972 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 3972
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3980 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 3980
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3988 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 3988
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c3996 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 3996
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4004 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4004
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4012 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4012
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4020 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4020
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4028 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4028
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4036 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4036
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4044 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4044
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4052 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4052
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4060 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4060
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4068 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4068
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4076 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4076
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4084 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4084
      8 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4092 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4092
      4 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4096 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4096
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4098 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4098
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4100 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4100
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4102 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4102
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4104 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4104
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4106 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4106
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4108 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4108
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4110 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4110
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4112 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4112
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4114 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4114
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4116 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4116
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4118 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4118
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4120 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4120
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4122 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4122
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4124 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4124
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4126 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4126
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4128 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4128
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4130 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4130
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4132 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4132
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4134 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4134
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4136 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4136
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4138 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4138
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4140 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4140
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4142 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4142
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4144 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4144
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4146 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4146
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4148 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4148
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4150 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4150
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4152 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4152
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4154 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4154
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4156 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4156
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4158 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4158
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4160 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4160
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4162 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4162
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4164 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4164
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4166 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4166
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4168 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4168
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4170 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4170
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4172 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4172
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4174 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4174
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4176 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4176
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4178 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4178
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4180 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4180
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4182 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4182
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4184 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4184
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4186 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4186
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4188 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4188
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4190 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4190
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4192 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4192
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4194 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4194
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4196 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4196
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4198 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4198
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4200 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4200
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4202 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4202
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4204 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4204
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4206 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4206
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4208 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4208
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4210 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4210
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4212 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4212
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4214 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4214
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4216 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4216
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4218 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4218
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4220 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4220
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4222 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4222
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4224 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4224
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4226 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4226
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4228 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4228
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4230 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4230
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4232 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4232
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4234 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4234
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4236 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4236
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4238 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4238
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4240 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4240
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4242 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4242
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4244 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4244
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4246 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4246
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4248 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4248
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4250 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4250
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4252 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4252
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4254 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4254
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4256 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4256
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4258 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4258
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4260 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4260
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4262 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4262
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4264 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4264
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4266 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4266
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4268 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4268
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4270 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4270
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4272 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4272
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4274 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4274
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4276 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4276
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4278 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4278
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4280 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4280
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4282 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4282
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4284 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4284
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4286 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4286
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4288 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4288
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4290 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4290
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4292 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4292
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4294 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4294
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4296 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4296
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4298 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4298
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4300 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4300
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4302 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4302
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4304 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4304
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4306 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4306
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4308 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4308
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4310 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4310
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4312 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4312
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4314 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4314
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4316 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4316
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4318 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4318
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4320 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4320
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4322 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4322
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4324 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4324
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4326 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4326
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4328 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4328
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4330 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4330
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4332 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4332
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4334 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4334
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4336 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4336
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4338 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4338
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4340 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4340
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4342 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4342
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4344 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4344
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4346 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4346
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4348 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4348
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4350 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4350
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4352 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4352
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4354 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4354
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4356 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4356
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4358 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4358
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4360 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4360
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4362 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4362
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4364 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4364
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4366 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4366
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4368 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4368
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4370 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4370
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4372 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4372
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4374 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4374
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4376 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4376
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4378 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4378
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4380 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4380
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4382 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4382
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4384 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4384
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4386 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4386
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4388 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4388
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4390 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4390
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4392 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4392
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4394 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4394
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4396 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4396
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4398 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4398
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4400 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4400
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4402 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4402
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4404 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4404
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4406 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4406
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4408 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4408
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4410 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4410
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4412 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4412
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4414 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4414
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4416 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4416
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4418 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4418
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4420 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4420
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4422 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4422
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4424 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4424
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4426 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4426
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4428 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4428
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4430 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4430
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4432 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4432
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4434 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4434
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4436 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4436
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4438 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4438
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4440 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4440
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4442 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4442
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4444 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4444
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4446 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4446
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4448 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4448
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4450 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4450
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4452 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4452
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4454 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4454
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4456 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4456
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4458 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4458
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4460 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4460
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4462 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4462
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4464 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4464
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4466 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4466
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4468 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4468
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4470 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4470
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4472 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4472
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4474 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4474
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4476 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4476
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4478 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4478
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4480 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4480
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4482 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4482
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4484 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4484
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4486 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4486
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4488 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4488
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4490 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4490
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4492 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4492
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4494 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4494
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4496 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4496
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4498 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4498
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4500 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4500
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4502 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4502
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4504 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4504
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4506 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4506
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4508 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4508
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4510 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4510
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4512 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4512
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4514 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4514
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4516 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4516
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4518 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4518
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4520 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4520
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4522 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4522
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4524 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4524
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4526 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4526
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4528 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4528
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4530 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4530
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4532 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4532
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4534 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4534
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4536 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4536
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4538 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4538
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4540 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4540
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4542 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4542
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4544 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4544
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4546 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4546
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4548 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4548
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4550 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4550
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4552 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4552
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4554 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4554
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4556 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4556
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4558 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4558
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4560 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4560
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4562 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4562
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4564 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4564
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4566 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4566
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4568 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4568
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4570 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4570
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4572 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4572
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4574 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4574
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4576 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4576
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4578 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4578
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4580 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4580
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4582 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4582
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4584 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4584
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4586 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4586
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4588 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4588
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4590 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4590
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4592 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4592
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4594 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4594
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4596 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4596
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4598 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4598
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4600 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4600
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4602 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4602
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4604 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4604
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4606 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4606
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4608 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4608
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4610 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4610
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4612 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4612
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4614 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4614
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4616 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4616
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4618 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4618
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4620 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4620
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4622 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4622
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4624 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4624
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4626 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4626
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4628 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4628
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4630 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4630
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4632 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4632
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4634 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4634
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4636 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4636
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4638 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4638
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4640 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4640
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4642 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4642
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4644 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4644
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4646 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4646
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4648 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4648
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4650 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4650
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4652 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4652
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4654 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4654
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4656 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4656
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4658 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4658
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4660 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4660
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4662 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4662
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4664 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4664
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4666 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4666
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4668 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4668
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4670 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4670
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4672 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4672
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4674 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4674
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4676 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4676
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4678 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4678
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4680 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4680
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4682 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4682
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4684 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4684
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4686 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4686
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4688 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4688
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4690 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4690
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4692 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4692
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4694 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4694
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4696 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4696
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4698 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4698
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4700 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4700
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4702 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4702
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4704 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4704
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4706 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4706
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4708 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4708
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4710 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4710
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4712 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4712
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4714 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4714
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4716 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4716
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4718 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4718
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4720 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4720
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4722 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4722
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4724 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4724
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4726 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4726
      2 = true} := by
  refine ⟨(), ?_⟩
  rw [packedWitness.choose_spec]
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
private def c4728 :
    {_u : Unit // checkSelectedBlock Twofold.dil2_8192 dil4_8192 packedWitness.choose 4728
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
    ∀ n, 3708 ≤ n → n < 4730 →
      checkSelectedRow Twofold.dil2_8192 dil4_8192 packedWitness.choose n = true :=
  (joinChecks (lo := 3708) (mid := 4364) (hi := 4730)
  (joinChecks (lo := 3708) (mid := 4180) (hi := 4364)
  (joinChecks (lo := 3708) (mid := 4068) (hi := 4180)
  (joinChecks (lo := 3708) (mid := 3884) (hi := 4068)
  (joinChecks (lo := 3708) (mid := 3796) (hi := 3884)
  (joinChecks (lo := 3708) (mid := 3748) (hi := 3796)
  (joinChecks (lo := 3708) (mid := 3724) (hi := 3748)
  (joinChecks (lo := 3708) (mid := 3716) (hi := 3724)
  (fun n hlo hhi => selectedBlock_at c3708.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3716.property hlo hhi))
  (joinChecks (lo := 3724) (mid := 3732) (hi := 3748)
  (fun n hlo hhi => selectedBlock_at c3724.property hlo hhi)
  (joinChecks (lo := 3732) (mid := 3740) (hi := 3748)
  (fun n hlo hhi => selectedBlock_at c3732.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3740.property hlo hhi))))
  (joinChecks (lo := 3748) (mid := 3772) (hi := 3796)
  (joinChecks (lo := 3748) (mid := 3756) (hi := 3772)
  (fun n hlo hhi => selectedBlock_at c3748.property hlo hhi)
  (joinChecks (lo := 3756) (mid := 3764) (hi := 3772)
  (fun n hlo hhi => selectedBlock_at c3756.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3764.property hlo hhi)))
  (joinChecks (lo := 3772) (mid := 3780) (hi := 3796)
  (fun n hlo hhi => selectedBlock_at c3772.property hlo hhi)
  (joinChecks (lo := 3780) (mid := 3788) (hi := 3796)
  (fun n hlo hhi => selectedBlock_at c3780.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3788.property hlo hhi)))))
  (joinChecks (lo := 3796) (mid := 3836) (hi := 3884)
  (joinChecks (lo := 3796) (mid := 3812) (hi := 3836)
  (joinChecks (lo := 3796) (mid := 3804) (hi := 3812)
  (fun n hlo hhi => selectedBlock_at c3796.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3804.property hlo hhi))
  (joinChecks (lo := 3812) (mid := 3820) (hi := 3836)
  (fun n hlo hhi => selectedBlock_at c3812.property hlo hhi)
  (joinChecks (lo := 3820) (mid := 3828) (hi := 3836)
  (fun n hlo hhi => selectedBlock_at c3820.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3828.property hlo hhi))))
  (joinChecks (lo := 3836) (mid := 3860) (hi := 3884)
  (joinChecks (lo := 3836) (mid := 3844) (hi := 3860)
  (fun n hlo hhi => selectedBlock_at c3836.property hlo hhi)
  (joinChecks (lo := 3844) (mid := 3852) (hi := 3860)
  (fun n hlo hhi => selectedBlock_at c3844.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3852.property hlo hhi)))
  (joinChecks (lo := 3860) (mid := 3868) (hi := 3884)
  (fun n hlo hhi => selectedBlock_at c3860.property hlo hhi)
  (joinChecks (lo := 3868) (mid := 3876) (hi := 3884)
  (fun n hlo hhi => selectedBlock_at c3868.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3876.property hlo hhi))))))
  (joinChecks (lo := 3884) (mid := 3972) (hi := 4068)
  (joinChecks (lo := 3884) (mid := 3924) (hi := 3972)
  (joinChecks (lo := 3884) (mid := 3900) (hi := 3924)
  (joinChecks (lo := 3884) (mid := 3892) (hi := 3900)
  (fun n hlo hhi => selectedBlock_at c3884.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3892.property hlo hhi))
  (joinChecks (lo := 3900) (mid := 3908) (hi := 3924)
  (fun n hlo hhi => selectedBlock_at c3900.property hlo hhi)
  (joinChecks (lo := 3908) (mid := 3916) (hi := 3924)
  (fun n hlo hhi => selectedBlock_at c3908.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3916.property hlo hhi))))
  (joinChecks (lo := 3924) (mid := 3948) (hi := 3972)
  (joinChecks (lo := 3924) (mid := 3932) (hi := 3948)
  (fun n hlo hhi => selectedBlock_at c3924.property hlo hhi)
  (joinChecks (lo := 3932) (mid := 3940) (hi := 3948)
  (fun n hlo hhi => selectedBlock_at c3932.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3940.property hlo hhi)))
  (joinChecks (lo := 3948) (mid := 3956) (hi := 3972)
  (fun n hlo hhi => selectedBlock_at c3948.property hlo hhi)
  (joinChecks (lo := 3956) (mid := 3964) (hi := 3972)
  (fun n hlo hhi => selectedBlock_at c3956.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3964.property hlo hhi)))))
  (joinChecks (lo := 3972) (mid := 4020) (hi := 4068)
  (joinChecks (lo := 3972) (mid := 3996) (hi := 4020)
  (joinChecks (lo := 3972) (mid := 3980) (hi := 3996)
  (fun n hlo hhi => selectedBlock_at c3972.property hlo hhi)
  (joinChecks (lo := 3980) (mid := 3988) (hi := 3996)
  (fun n hlo hhi => selectedBlock_at c3980.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c3988.property hlo hhi)))
  (joinChecks (lo := 3996) (mid := 4004) (hi := 4020)
  (fun n hlo hhi => selectedBlock_at c3996.property hlo hhi)
  (joinChecks (lo := 4004) (mid := 4012) (hi := 4020)
  (fun n hlo hhi => selectedBlock_at c4004.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4012.property hlo hhi))))
  (joinChecks (lo := 4020) (mid := 4044) (hi := 4068)
  (joinChecks (lo := 4020) (mid := 4028) (hi := 4044)
  (fun n hlo hhi => selectedBlock_at c4020.property hlo hhi)
  (joinChecks (lo := 4028) (mid := 4036) (hi := 4044)
  (fun n hlo hhi => selectedBlock_at c4028.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4036.property hlo hhi)))
  (joinChecks (lo := 4044) (mid := 4052) (hi := 4068)
  (fun n hlo hhi => selectedBlock_at c4044.property hlo hhi)
  (joinChecks (lo := 4052) (mid := 4060) (hi := 4068)
  (fun n hlo hhi => selectedBlock_at c4052.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4060.property hlo hhi)))))))
  (joinChecks (lo := 4068) (mid := 4134) (hi := 4180)
  (joinChecks (lo := 4068) (mid := 4110) (hi := 4134)
  (joinChecks (lo := 4068) (mid := 4098) (hi := 4110)
  (joinChecks (lo := 4068) (mid := 4084) (hi := 4098)
  (joinChecks (lo := 4068) (mid := 4076) (hi := 4084)
  (fun n hlo hhi => selectedBlock_at c4068.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4076.property hlo hhi))
  (joinChecks (lo := 4084) (mid := 4092) (hi := 4098)
  (fun n hlo hhi => selectedBlock_at c4084.property hlo hhi)
  (joinChecks (lo := 4092) (mid := 4096) (hi := 4098)
  (fun n hlo hhi => selectedBlock_at c4092.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4096.property hlo hhi))))
  (joinChecks (lo := 4098) (mid := 4104) (hi := 4110)
  (joinChecks (lo := 4098) (mid := 4100) (hi := 4104)
  (fun n hlo hhi => selectedBlock_at c4098.property hlo hhi)
  (joinChecks (lo := 4100) (mid := 4102) (hi := 4104)
  (fun n hlo hhi => selectedBlock_at c4100.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4102.property hlo hhi)))
  (joinChecks (lo := 4104) (mid := 4106) (hi := 4110)
  (fun n hlo hhi => selectedBlock_at c4104.property hlo hhi)
  (joinChecks (lo := 4106) (mid := 4108) (hi := 4110)
  (fun n hlo hhi => selectedBlock_at c4106.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4108.property hlo hhi)))))
  (joinChecks (lo := 4110) (mid := 4122) (hi := 4134)
  (joinChecks (lo := 4110) (mid := 4116) (hi := 4122)
  (joinChecks (lo := 4110) (mid := 4112) (hi := 4116)
  (fun n hlo hhi => selectedBlock_at c4110.property hlo hhi)
  (joinChecks (lo := 4112) (mid := 4114) (hi := 4116)
  (fun n hlo hhi => selectedBlock_at c4112.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4114.property hlo hhi)))
  (joinChecks (lo := 4116) (mid := 4118) (hi := 4122)
  (fun n hlo hhi => selectedBlock_at c4116.property hlo hhi)
  (joinChecks (lo := 4118) (mid := 4120) (hi := 4122)
  (fun n hlo hhi => selectedBlock_at c4118.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4120.property hlo hhi))))
  (joinChecks (lo := 4122) (mid := 4128) (hi := 4134)
  (joinChecks (lo := 4122) (mid := 4124) (hi := 4128)
  (fun n hlo hhi => selectedBlock_at c4122.property hlo hhi)
  (joinChecks (lo := 4124) (mid := 4126) (hi := 4128)
  (fun n hlo hhi => selectedBlock_at c4124.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4126.property hlo hhi)))
  (joinChecks (lo := 4128) (mid := 4130) (hi := 4134)
  (fun n hlo hhi => selectedBlock_at c4128.property hlo hhi)
  (joinChecks (lo := 4130) (mid := 4132) (hi := 4134)
  (fun n hlo hhi => selectedBlock_at c4130.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4132.property hlo hhi))))))
  (joinChecks (lo := 4134) (mid := 4156) (hi := 4180)
  (joinChecks (lo := 4134) (mid := 4144) (hi := 4156)
  (joinChecks (lo := 4134) (mid := 4138) (hi := 4144)
  (joinChecks (lo := 4134) (mid := 4136) (hi := 4138)
  (fun n hlo hhi => selectedBlock_at c4134.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4136.property hlo hhi))
  (joinChecks (lo := 4138) (mid := 4140) (hi := 4144)
  (fun n hlo hhi => selectedBlock_at c4138.property hlo hhi)
  (joinChecks (lo := 4140) (mid := 4142) (hi := 4144)
  (fun n hlo hhi => selectedBlock_at c4140.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4142.property hlo hhi))))
  (joinChecks (lo := 4144) (mid := 4150) (hi := 4156)
  (joinChecks (lo := 4144) (mid := 4146) (hi := 4150)
  (fun n hlo hhi => selectedBlock_at c4144.property hlo hhi)
  (joinChecks (lo := 4146) (mid := 4148) (hi := 4150)
  (fun n hlo hhi => selectedBlock_at c4146.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4148.property hlo hhi)))
  (joinChecks (lo := 4150) (mid := 4152) (hi := 4156)
  (fun n hlo hhi => selectedBlock_at c4150.property hlo hhi)
  (joinChecks (lo := 4152) (mid := 4154) (hi := 4156)
  (fun n hlo hhi => selectedBlock_at c4152.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4154.property hlo hhi)))))
  (joinChecks (lo := 4156) (mid := 4168) (hi := 4180)
  (joinChecks (lo := 4156) (mid := 4162) (hi := 4168)
  (joinChecks (lo := 4156) (mid := 4158) (hi := 4162)
  (fun n hlo hhi => selectedBlock_at c4156.property hlo hhi)
  (joinChecks (lo := 4158) (mid := 4160) (hi := 4162)
  (fun n hlo hhi => selectedBlock_at c4158.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4160.property hlo hhi)))
  (joinChecks (lo := 4162) (mid := 4164) (hi := 4168)
  (fun n hlo hhi => selectedBlock_at c4162.property hlo hhi)
  (joinChecks (lo := 4164) (mid := 4166) (hi := 4168)
  (fun n hlo hhi => selectedBlock_at c4164.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4166.property hlo hhi))))
  (joinChecks (lo := 4168) (mid := 4174) (hi := 4180)
  (joinChecks (lo := 4168) (mid := 4170) (hi := 4174)
  (fun n hlo hhi => selectedBlock_at c4168.property hlo hhi)
  (joinChecks (lo := 4170) (mid := 4172) (hi := 4174)
  (fun n hlo hhi => selectedBlock_at c4170.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4172.property hlo hhi)))
  (joinChecks (lo := 4174) (mid := 4176) (hi := 4180)
  (fun n hlo hhi => selectedBlock_at c4174.property hlo hhi)
  (joinChecks (lo := 4176) (mid := 4178) (hi := 4180)
  (fun n hlo hhi => selectedBlock_at c4176.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4178.property hlo hhi))))))))
  (joinChecks (lo := 4180) (mid := 4272) (hi := 4364)
  (joinChecks (lo := 4180) (mid := 4226) (hi := 4272)
  (joinChecks (lo := 4180) (mid := 4202) (hi := 4226)
  (joinChecks (lo := 4180) (mid := 4190) (hi := 4202)
  (joinChecks (lo := 4180) (mid := 4184) (hi := 4190)
  (joinChecks (lo := 4180) (mid := 4182) (hi := 4184)
  (fun n hlo hhi => selectedBlock_at c4180.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4182.property hlo hhi))
  (joinChecks (lo := 4184) (mid := 4186) (hi := 4190)
  (fun n hlo hhi => selectedBlock_at c4184.property hlo hhi)
  (joinChecks (lo := 4186) (mid := 4188) (hi := 4190)
  (fun n hlo hhi => selectedBlock_at c4186.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4188.property hlo hhi))))
  (joinChecks (lo := 4190) (mid := 4196) (hi := 4202)
  (joinChecks (lo := 4190) (mid := 4192) (hi := 4196)
  (fun n hlo hhi => selectedBlock_at c4190.property hlo hhi)
  (joinChecks (lo := 4192) (mid := 4194) (hi := 4196)
  (fun n hlo hhi => selectedBlock_at c4192.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4194.property hlo hhi)))
  (joinChecks (lo := 4196) (mid := 4198) (hi := 4202)
  (fun n hlo hhi => selectedBlock_at c4196.property hlo hhi)
  (joinChecks (lo := 4198) (mid := 4200) (hi := 4202)
  (fun n hlo hhi => selectedBlock_at c4198.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4200.property hlo hhi)))))
  (joinChecks (lo := 4202) (mid := 4214) (hi := 4226)
  (joinChecks (lo := 4202) (mid := 4208) (hi := 4214)
  (joinChecks (lo := 4202) (mid := 4204) (hi := 4208)
  (fun n hlo hhi => selectedBlock_at c4202.property hlo hhi)
  (joinChecks (lo := 4204) (mid := 4206) (hi := 4208)
  (fun n hlo hhi => selectedBlock_at c4204.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4206.property hlo hhi)))
  (joinChecks (lo := 4208) (mid := 4210) (hi := 4214)
  (fun n hlo hhi => selectedBlock_at c4208.property hlo hhi)
  (joinChecks (lo := 4210) (mid := 4212) (hi := 4214)
  (fun n hlo hhi => selectedBlock_at c4210.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4212.property hlo hhi))))
  (joinChecks (lo := 4214) (mid := 4220) (hi := 4226)
  (joinChecks (lo := 4214) (mid := 4216) (hi := 4220)
  (fun n hlo hhi => selectedBlock_at c4214.property hlo hhi)
  (joinChecks (lo := 4216) (mid := 4218) (hi := 4220)
  (fun n hlo hhi => selectedBlock_at c4216.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4218.property hlo hhi)))
  (joinChecks (lo := 4220) (mid := 4222) (hi := 4226)
  (fun n hlo hhi => selectedBlock_at c4220.property hlo hhi)
  (joinChecks (lo := 4222) (mid := 4224) (hi := 4226)
  (fun n hlo hhi => selectedBlock_at c4222.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4224.property hlo hhi))))))
  (joinChecks (lo := 4226) (mid := 4248) (hi := 4272)
  (joinChecks (lo := 4226) (mid := 4236) (hi := 4248)
  (joinChecks (lo := 4226) (mid := 4230) (hi := 4236)
  (joinChecks (lo := 4226) (mid := 4228) (hi := 4230)
  (fun n hlo hhi => selectedBlock_at c4226.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4228.property hlo hhi))
  (joinChecks (lo := 4230) (mid := 4232) (hi := 4236)
  (fun n hlo hhi => selectedBlock_at c4230.property hlo hhi)
  (joinChecks (lo := 4232) (mid := 4234) (hi := 4236)
  (fun n hlo hhi => selectedBlock_at c4232.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4234.property hlo hhi))))
  (joinChecks (lo := 4236) (mid := 4242) (hi := 4248)
  (joinChecks (lo := 4236) (mid := 4238) (hi := 4242)
  (fun n hlo hhi => selectedBlock_at c4236.property hlo hhi)
  (joinChecks (lo := 4238) (mid := 4240) (hi := 4242)
  (fun n hlo hhi => selectedBlock_at c4238.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4240.property hlo hhi)))
  (joinChecks (lo := 4242) (mid := 4244) (hi := 4248)
  (fun n hlo hhi => selectedBlock_at c4242.property hlo hhi)
  (joinChecks (lo := 4244) (mid := 4246) (hi := 4248)
  (fun n hlo hhi => selectedBlock_at c4244.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4246.property hlo hhi)))))
  (joinChecks (lo := 4248) (mid := 4260) (hi := 4272)
  (joinChecks (lo := 4248) (mid := 4254) (hi := 4260)
  (joinChecks (lo := 4248) (mid := 4250) (hi := 4254)
  (fun n hlo hhi => selectedBlock_at c4248.property hlo hhi)
  (joinChecks (lo := 4250) (mid := 4252) (hi := 4254)
  (fun n hlo hhi => selectedBlock_at c4250.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4252.property hlo hhi)))
  (joinChecks (lo := 4254) (mid := 4256) (hi := 4260)
  (fun n hlo hhi => selectedBlock_at c4254.property hlo hhi)
  (joinChecks (lo := 4256) (mid := 4258) (hi := 4260)
  (fun n hlo hhi => selectedBlock_at c4256.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4258.property hlo hhi))))
  (joinChecks (lo := 4260) (mid := 4266) (hi := 4272)
  (joinChecks (lo := 4260) (mid := 4262) (hi := 4266)
  (fun n hlo hhi => selectedBlock_at c4260.property hlo hhi)
  (joinChecks (lo := 4262) (mid := 4264) (hi := 4266)
  (fun n hlo hhi => selectedBlock_at c4262.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4264.property hlo hhi)))
  (joinChecks (lo := 4266) (mid := 4268) (hi := 4272)
  (fun n hlo hhi => selectedBlock_at c4266.property hlo hhi)
  (joinChecks (lo := 4268) (mid := 4270) (hi := 4272)
  (fun n hlo hhi => selectedBlock_at c4268.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4270.property hlo hhi)))))))
  (joinChecks (lo := 4272) (mid := 4318) (hi := 4364)
  (joinChecks (lo := 4272) (mid := 4294) (hi := 4318)
  (joinChecks (lo := 4272) (mid := 4282) (hi := 4294)
  (joinChecks (lo := 4272) (mid := 4276) (hi := 4282)
  (joinChecks (lo := 4272) (mid := 4274) (hi := 4276)
  (fun n hlo hhi => selectedBlock_at c4272.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4274.property hlo hhi))
  (joinChecks (lo := 4276) (mid := 4278) (hi := 4282)
  (fun n hlo hhi => selectedBlock_at c4276.property hlo hhi)
  (joinChecks (lo := 4278) (mid := 4280) (hi := 4282)
  (fun n hlo hhi => selectedBlock_at c4278.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4280.property hlo hhi))))
  (joinChecks (lo := 4282) (mid := 4288) (hi := 4294)
  (joinChecks (lo := 4282) (mid := 4284) (hi := 4288)
  (fun n hlo hhi => selectedBlock_at c4282.property hlo hhi)
  (joinChecks (lo := 4284) (mid := 4286) (hi := 4288)
  (fun n hlo hhi => selectedBlock_at c4284.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4286.property hlo hhi)))
  (joinChecks (lo := 4288) (mid := 4290) (hi := 4294)
  (fun n hlo hhi => selectedBlock_at c4288.property hlo hhi)
  (joinChecks (lo := 4290) (mid := 4292) (hi := 4294)
  (fun n hlo hhi => selectedBlock_at c4290.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4292.property hlo hhi)))))
  (joinChecks (lo := 4294) (mid := 4306) (hi := 4318)
  (joinChecks (lo := 4294) (mid := 4300) (hi := 4306)
  (joinChecks (lo := 4294) (mid := 4296) (hi := 4300)
  (fun n hlo hhi => selectedBlock_at c4294.property hlo hhi)
  (joinChecks (lo := 4296) (mid := 4298) (hi := 4300)
  (fun n hlo hhi => selectedBlock_at c4296.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4298.property hlo hhi)))
  (joinChecks (lo := 4300) (mid := 4302) (hi := 4306)
  (fun n hlo hhi => selectedBlock_at c4300.property hlo hhi)
  (joinChecks (lo := 4302) (mid := 4304) (hi := 4306)
  (fun n hlo hhi => selectedBlock_at c4302.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4304.property hlo hhi))))
  (joinChecks (lo := 4306) (mid := 4312) (hi := 4318)
  (joinChecks (lo := 4306) (mid := 4308) (hi := 4312)
  (fun n hlo hhi => selectedBlock_at c4306.property hlo hhi)
  (joinChecks (lo := 4308) (mid := 4310) (hi := 4312)
  (fun n hlo hhi => selectedBlock_at c4308.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4310.property hlo hhi)))
  (joinChecks (lo := 4312) (mid := 4314) (hi := 4318)
  (fun n hlo hhi => selectedBlock_at c4312.property hlo hhi)
  (joinChecks (lo := 4314) (mid := 4316) (hi := 4318)
  (fun n hlo hhi => selectedBlock_at c4314.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4316.property hlo hhi))))))
  (joinChecks (lo := 4318) (mid := 4340) (hi := 4364)
  (joinChecks (lo := 4318) (mid := 4328) (hi := 4340)
  (joinChecks (lo := 4318) (mid := 4322) (hi := 4328)
  (joinChecks (lo := 4318) (mid := 4320) (hi := 4322)
  (fun n hlo hhi => selectedBlock_at c4318.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4320.property hlo hhi))
  (joinChecks (lo := 4322) (mid := 4324) (hi := 4328)
  (fun n hlo hhi => selectedBlock_at c4322.property hlo hhi)
  (joinChecks (lo := 4324) (mid := 4326) (hi := 4328)
  (fun n hlo hhi => selectedBlock_at c4324.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4326.property hlo hhi))))
  (joinChecks (lo := 4328) (mid := 4334) (hi := 4340)
  (joinChecks (lo := 4328) (mid := 4330) (hi := 4334)
  (fun n hlo hhi => selectedBlock_at c4328.property hlo hhi)
  (joinChecks (lo := 4330) (mid := 4332) (hi := 4334)
  (fun n hlo hhi => selectedBlock_at c4330.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4332.property hlo hhi)))
  (joinChecks (lo := 4334) (mid := 4336) (hi := 4340)
  (fun n hlo hhi => selectedBlock_at c4334.property hlo hhi)
  (joinChecks (lo := 4336) (mid := 4338) (hi := 4340)
  (fun n hlo hhi => selectedBlock_at c4336.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4338.property hlo hhi)))))
  (joinChecks (lo := 4340) (mid := 4352) (hi := 4364)
  (joinChecks (lo := 4340) (mid := 4346) (hi := 4352)
  (joinChecks (lo := 4340) (mid := 4342) (hi := 4346)
  (fun n hlo hhi => selectedBlock_at c4340.property hlo hhi)
  (joinChecks (lo := 4342) (mid := 4344) (hi := 4346)
  (fun n hlo hhi => selectedBlock_at c4342.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4344.property hlo hhi)))
  (joinChecks (lo := 4346) (mid := 4348) (hi := 4352)
  (fun n hlo hhi => selectedBlock_at c4346.property hlo hhi)
  (joinChecks (lo := 4348) (mid := 4350) (hi := 4352)
  (fun n hlo hhi => selectedBlock_at c4348.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4350.property hlo hhi))))
  (joinChecks (lo := 4352) (mid := 4358) (hi := 4364)
  (joinChecks (lo := 4352) (mid := 4354) (hi := 4358)
  (fun n hlo hhi => selectedBlock_at c4352.property hlo hhi)
  (joinChecks (lo := 4354) (mid := 4356) (hi := 4358)
  (fun n hlo hhi => selectedBlock_at c4354.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4356.property hlo hhi)))
  (joinChecks (lo := 4358) (mid := 4360) (hi := 4364)
  (fun n hlo hhi => selectedBlock_at c4358.property hlo hhi)
  (joinChecks (lo := 4360) (mid := 4362) (hi := 4364)
  (fun n hlo hhi => selectedBlock_at c4360.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4362.property hlo hhi)))))))))
  (joinChecks (lo := 4364) (mid := 4546) (hi := 4730)
  (joinChecks (lo := 4364) (mid := 4454) (hi := 4546)
  (joinChecks (lo := 4364) (mid := 4408) (hi := 4454)
  (joinChecks (lo := 4364) (mid := 4386) (hi := 4408)
  (joinChecks (lo := 4364) (mid := 4374) (hi := 4386)
  (joinChecks (lo := 4364) (mid := 4368) (hi := 4374)
  (joinChecks (lo := 4364) (mid := 4366) (hi := 4368)
  (fun n hlo hhi => selectedBlock_at c4364.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4366.property hlo hhi))
  (joinChecks (lo := 4368) (mid := 4370) (hi := 4374)
  (fun n hlo hhi => selectedBlock_at c4368.property hlo hhi)
  (joinChecks (lo := 4370) (mid := 4372) (hi := 4374)
  (fun n hlo hhi => selectedBlock_at c4370.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4372.property hlo hhi))))
  (joinChecks (lo := 4374) (mid := 4380) (hi := 4386)
  (joinChecks (lo := 4374) (mid := 4376) (hi := 4380)
  (fun n hlo hhi => selectedBlock_at c4374.property hlo hhi)
  (joinChecks (lo := 4376) (mid := 4378) (hi := 4380)
  (fun n hlo hhi => selectedBlock_at c4376.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4378.property hlo hhi)))
  (joinChecks (lo := 4380) (mid := 4382) (hi := 4386)
  (fun n hlo hhi => selectedBlock_at c4380.property hlo hhi)
  (joinChecks (lo := 4382) (mid := 4384) (hi := 4386)
  (fun n hlo hhi => selectedBlock_at c4382.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4384.property hlo hhi)))))
  (joinChecks (lo := 4386) (mid := 4396) (hi := 4408)
  (joinChecks (lo := 4386) (mid := 4390) (hi := 4396)
  (joinChecks (lo := 4386) (mid := 4388) (hi := 4390)
  (fun n hlo hhi => selectedBlock_at c4386.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4388.property hlo hhi))
  (joinChecks (lo := 4390) (mid := 4392) (hi := 4396)
  (fun n hlo hhi => selectedBlock_at c4390.property hlo hhi)
  (joinChecks (lo := 4392) (mid := 4394) (hi := 4396)
  (fun n hlo hhi => selectedBlock_at c4392.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4394.property hlo hhi))))
  (joinChecks (lo := 4396) (mid := 4402) (hi := 4408)
  (joinChecks (lo := 4396) (mid := 4398) (hi := 4402)
  (fun n hlo hhi => selectedBlock_at c4396.property hlo hhi)
  (joinChecks (lo := 4398) (mid := 4400) (hi := 4402)
  (fun n hlo hhi => selectedBlock_at c4398.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4400.property hlo hhi)))
  (joinChecks (lo := 4402) (mid := 4404) (hi := 4408)
  (fun n hlo hhi => selectedBlock_at c4402.property hlo hhi)
  (joinChecks (lo := 4404) (mid := 4406) (hi := 4408)
  (fun n hlo hhi => selectedBlock_at c4404.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4406.property hlo hhi))))))
  (joinChecks (lo := 4408) (mid := 4430) (hi := 4454)
  (joinChecks (lo := 4408) (mid := 4418) (hi := 4430)
  (joinChecks (lo := 4408) (mid := 4412) (hi := 4418)
  (joinChecks (lo := 4408) (mid := 4410) (hi := 4412)
  (fun n hlo hhi => selectedBlock_at c4408.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4410.property hlo hhi))
  (joinChecks (lo := 4412) (mid := 4414) (hi := 4418)
  (fun n hlo hhi => selectedBlock_at c4412.property hlo hhi)
  (joinChecks (lo := 4414) (mid := 4416) (hi := 4418)
  (fun n hlo hhi => selectedBlock_at c4414.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4416.property hlo hhi))))
  (joinChecks (lo := 4418) (mid := 4424) (hi := 4430)
  (joinChecks (lo := 4418) (mid := 4420) (hi := 4424)
  (fun n hlo hhi => selectedBlock_at c4418.property hlo hhi)
  (joinChecks (lo := 4420) (mid := 4422) (hi := 4424)
  (fun n hlo hhi => selectedBlock_at c4420.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4422.property hlo hhi)))
  (joinChecks (lo := 4424) (mid := 4426) (hi := 4430)
  (fun n hlo hhi => selectedBlock_at c4424.property hlo hhi)
  (joinChecks (lo := 4426) (mid := 4428) (hi := 4430)
  (fun n hlo hhi => selectedBlock_at c4426.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4428.property hlo hhi)))))
  (joinChecks (lo := 4430) (mid := 4442) (hi := 4454)
  (joinChecks (lo := 4430) (mid := 4436) (hi := 4442)
  (joinChecks (lo := 4430) (mid := 4432) (hi := 4436)
  (fun n hlo hhi => selectedBlock_at c4430.property hlo hhi)
  (joinChecks (lo := 4432) (mid := 4434) (hi := 4436)
  (fun n hlo hhi => selectedBlock_at c4432.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4434.property hlo hhi)))
  (joinChecks (lo := 4436) (mid := 4438) (hi := 4442)
  (fun n hlo hhi => selectedBlock_at c4436.property hlo hhi)
  (joinChecks (lo := 4438) (mid := 4440) (hi := 4442)
  (fun n hlo hhi => selectedBlock_at c4438.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4440.property hlo hhi))))
  (joinChecks (lo := 4442) (mid := 4448) (hi := 4454)
  (joinChecks (lo := 4442) (mid := 4444) (hi := 4448)
  (fun n hlo hhi => selectedBlock_at c4442.property hlo hhi)
  (joinChecks (lo := 4444) (mid := 4446) (hi := 4448)
  (fun n hlo hhi => selectedBlock_at c4444.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4446.property hlo hhi)))
  (joinChecks (lo := 4448) (mid := 4450) (hi := 4454)
  (fun n hlo hhi => selectedBlock_at c4448.property hlo hhi)
  (joinChecks (lo := 4450) (mid := 4452) (hi := 4454)
  (fun n hlo hhi => selectedBlock_at c4450.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4452.property hlo hhi)))))))
  (joinChecks (lo := 4454) (mid := 4500) (hi := 4546)
  (joinChecks (lo := 4454) (mid := 4476) (hi := 4500)
  (joinChecks (lo := 4454) (mid := 4464) (hi := 4476)
  (joinChecks (lo := 4454) (mid := 4458) (hi := 4464)
  (joinChecks (lo := 4454) (mid := 4456) (hi := 4458)
  (fun n hlo hhi => selectedBlock_at c4454.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4456.property hlo hhi))
  (joinChecks (lo := 4458) (mid := 4460) (hi := 4464)
  (fun n hlo hhi => selectedBlock_at c4458.property hlo hhi)
  (joinChecks (lo := 4460) (mid := 4462) (hi := 4464)
  (fun n hlo hhi => selectedBlock_at c4460.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4462.property hlo hhi))))
  (joinChecks (lo := 4464) (mid := 4470) (hi := 4476)
  (joinChecks (lo := 4464) (mid := 4466) (hi := 4470)
  (fun n hlo hhi => selectedBlock_at c4464.property hlo hhi)
  (joinChecks (lo := 4466) (mid := 4468) (hi := 4470)
  (fun n hlo hhi => selectedBlock_at c4466.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4468.property hlo hhi)))
  (joinChecks (lo := 4470) (mid := 4472) (hi := 4476)
  (fun n hlo hhi => selectedBlock_at c4470.property hlo hhi)
  (joinChecks (lo := 4472) (mid := 4474) (hi := 4476)
  (fun n hlo hhi => selectedBlock_at c4472.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4474.property hlo hhi)))))
  (joinChecks (lo := 4476) (mid := 4488) (hi := 4500)
  (joinChecks (lo := 4476) (mid := 4482) (hi := 4488)
  (joinChecks (lo := 4476) (mid := 4478) (hi := 4482)
  (fun n hlo hhi => selectedBlock_at c4476.property hlo hhi)
  (joinChecks (lo := 4478) (mid := 4480) (hi := 4482)
  (fun n hlo hhi => selectedBlock_at c4478.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4480.property hlo hhi)))
  (joinChecks (lo := 4482) (mid := 4484) (hi := 4488)
  (fun n hlo hhi => selectedBlock_at c4482.property hlo hhi)
  (joinChecks (lo := 4484) (mid := 4486) (hi := 4488)
  (fun n hlo hhi => selectedBlock_at c4484.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4486.property hlo hhi))))
  (joinChecks (lo := 4488) (mid := 4494) (hi := 4500)
  (joinChecks (lo := 4488) (mid := 4490) (hi := 4494)
  (fun n hlo hhi => selectedBlock_at c4488.property hlo hhi)
  (joinChecks (lo := 4490) (mid := 4492) (hi := 4494)
  (fun n hlo hhi => selectedBlock_at c4490.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4492.property hlo hhi)))
  (joinChecks (lo := 4494) (mid := 4496) (hi := 4500)
  (fun n hlo hhi => selectedBlock_at c4494.property hlo hhi)
  (joinChecks (lo := 4496) (mid := 4498) (hi := 4500)
  (fun n hlo hhi => selectedBlock_at c4496.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4498.property hlo hhi))))))
  (joinChecks (lo := 4500) (mid := 4522) (hi := 4546)
  (joinChecks (lo := 4500) (mid := 4510) (hi := 4522)
  (joinChecks (lo := 4500) (mid := 4504) (hi := 4510)
  (joinChecks (lo := 4500) (mid := 4502) (hi := 4504)
  (fun n hlo hhi => selectedBlock_at c4500.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4502.property hlo hhi))
  (joinChecks (lo := 4504) (mid := 4506) (hi := 4510)
  (fun n hlo hhi => selectedBlock_at c4504.property hlo hhi)
  (joinChecks (lo := 4506) (mid := 4508) (hi := 4510)
  (fun n hlo hhi => selectedBlock_at c4506.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4508.property hlo hhi))))
  (joinChecks (lo := 4510) (mid := 4516) (hi := 4522)
  (joinChecks (lo := 4510) (mid := 4512) (hi := 4516)
  (fun n hlo hhi => selectedBlock_at c4510.property hlo hhi)
  (joinChecks (lo := 4512) (mid := 4514) (hi := 4516)
  (fun n hlo hhi => selectedBlock_at c4512.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4514.property hlo hhi)))
  (joinChecks (lo := 4516) (mid := 4518) (hi := 4522)
  (fun n hlo hhi => selectedBlock_at c4516.property hlo hhi)
  (joinChecks (lo := 4518) (mid := 4520) (hi := 4522)
  (fun n hlo hhi => selectedBlock_at c4518.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4520.property hlo hhi)))))
  (joinChecks (lo := 4522) (mid := 4534) (hi := 4546)
  (joinChecks (lo := 4522) (mid := 4528) (hi := 4534)
  (joinChecks (lo := 4522) (mid := 4524) (hi := 4528)
  (fun n hlo hhi => selectedBlock_at c4522.property hlo hhi)
  (joinChecks (lo := 4524) (mid := 4526) (hi := 4528)
  (fun n hlo hhi => selectedBlock_at c4524.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4526.property hlo hhi)))
  (joinChecks (lo := 4528) (mid := 4530) (hi := 4534)
  (fun n hlo hhi => selectedBlock_at c4528.property hlo hhi)
  (joinChecks (lo := 4530) (mid := 4532) (hi := 4534)
  (fun n hlo hhi => selectedBlock_at c4530.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4532.property hlo hhi))))
  (joinChecks (lo := 4534) (mid := 4540) (hi := 4546)
  (joinChecks (lo := 4534) (mid := 4536) (hi := 4540)
  (fun n hlo hhi => selectedBlock_at c4534.property hlo hhi)
  (joinChecks (lo := 4536) (mid := 4538) (hi := 4540)
  (fun n hlo hhi => selectedBlock_at c4536.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4538.property hlo hhi)))
  (joinChecks (lo := 4540) (mid := 4542) (hi := 4546)
  (fun n hlo hhi => selectedBlock_at c4540.property hlo hhi)
  (joinChecks (lo := 4542) (mid := 4544) (hi := 4546)
  (fun n hlo hhi => selectedBlock_at c4542.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4544.property hlo hhi))))))))
  (joinChecks (lo := 4546) (mid := 4638) (hi := 4730)
  (joinChecks (lo := 4546) (mid := 4592) (hi := 4638)
  (joinChecks (lo := 4546) (mid := 4568) (hi := 4592)
  (joinChecks (lo := 4546) (mid := 4556) (hi := 4568)
  (joinChecks (lo := 4546) (mid := 4550) (hi := 4556)
  (joinChecks (lo := 4546) (mid := 4548) (hi := 4550)
  (fun n hlo hhi => selectedBlock_at c4546.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4548.property hlo hhi))
  (joinChecks (lo := 4550) (mid := 4552) (hi := 4556)
  (fun n hlo hhi => selectedBlock_at c4550.property hlo hhi)
  (joinChecks (lo := 4552) (mid := 4554) (hi := 4556)
  (fun n hlo hhi => selectedBlock_at c4552.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4554.property hlo hhi))))
  (joinChecks (lo := 4556) (mid := 4562) (hi := 4568)
  (joinChecks (lo := 4556) (mid := 4558) (hi := 4562)
  (fun n hlo hhi => selectedBlock_at c4556.property hlo hhi)
  (joinChecks (lo := 4558) (mid := 4560) (hi := 4562)
  (fun n hlo hhi => selectedBlock_at c4558.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4560.property hlo hhi)))
  (joinChecks (lo := 4562) (mid := 4564) (hi := 4568)
  (fun n hlo hhi => selectedBlock_at c4562.property hlo hhi)
  (joinChecks (lo := 4564) (mid := 4566) (hi := 4568)
  (fun n hlo hhi => selectedBlock_at c4564.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4566.property hlo hhi)))))
  (joinChecks (lo := 4568) (mid := 4580) (hi := 4592)
  (joinChecks (lo := 4568) (mid := 4574) (hi := 4580)
  (joinChecks (lo := 4568) (mid := 4570) (hi := 4574)
  (fun n hlo hhi => selectedBlock_at c4568.property hlo hhi)
  (joinChecks (lo := 4570) (mid := 4572) (hi := 4574)
  (fun n hlo hhi => selectedBlock_at c4570.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4572.property hlo hhi)))
  (joinChecks (lo := 4574) (mid := 4576) (hi := 4580)
  (fun n hlo hhi => selectedBlock_at c4574.property hlo hhi)
  (joinChecks (lo := 4576) (mid := 4578) (hi := 4580)
  (fun n hlo hhi => selectedBlock_at c4576.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4578.property hlo hhi))))
  (joinChecks (lo := 4580) (mid := 4586) (hi := 4592)
  (joinChecks (lo := 4580) (mid := 4582) (hi := 4586)
  (fun n hlo hhi => selectedBlock_at c4580.property hlo hhi)
  (joinChecks (lo := 4582) (mid := 4584) (hi := 4586)
  (fun n hlo hhi => selectedBlock_at c4582.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4584.property hlo hhi)))
  (joinChecks (lo := 4586) (mid := 4588) (hi := 4592)
  (fun n hlo hhi => selectedBlock_at c4586.property hlo hhi)
  (joinChecks (lo := 4588) (mid := 4590) (hi := 4592)
  (fun n hlo hhi => selectedBlock_at c4588.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4590.property hlo hhi))))))
  (joinChecks (lo := 4592) (mid := 4614) (hi := 4638)
  (joinChecks (lo := 4592) (mid := 4602) (hi := 4614)
  (joinChecks (lo := 4592) (mid := 4596) (hi := 4602)
  (joinChecks (lo := 4592) (mid := 4594) (hi := 4596)
  (fun n hlo hhi => selectedBlock_at c4592.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4594.property hlo hhi))
  (joinChecks (lo := 4596) (mid := 4598) (hi := 4602)
  (fun n hlo hhi => selectedBlock_at c4596.property hlo hhi)
  (joinChecks (lo := 4598) (mid := 4600) (hi := 4602)
  (fun n hlo hhi => selectedBlock_at c4598.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4600.property hlo hhi))))
  (joinChecks (lo := 4602) (mid := 4608) (hi := 4614)
  (joinChecks (lo := 4602) (mid := 4604) (hi := 4608)
  (fun n hlo hhi => selectedBlock_at c4602.property hlo hhi)
  (joinChecks (lo := 4604) (mid := 4606) (hi := 4608)
  (fun n hlo hhi => selectedBlock_at c4604.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4606.property hlo hhi)))
  (joinChecks (lo := 4608) (mid := 4610) (hi := 4614)
  (fun n hlo hhi => selectedBlock_at c4608.property hlo hhi)
  (joinChecks (lo := 4610) (mid := 4612) (hi := 4614)
  (fun n hlo hhi => selectedBlock_at c4610.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4612.property hlo hhi)))))
  (joinChecks (lo := 4614) (mid := 4626) (hi := 4638)
  (joinChecks (lo := 4614) (mid := 4620) (hi := 4626)
  (joinChecks (lo := 4614) (mid := 4616) (hi := 4620)
  (fun n hlo hhi => selectedBlock_at c4614.property hlo hhi)
  (joinChecks (lo := 4616) (mid := 4618) (hi := 4620)
  (fun n hlo hhi => selectedBlock_at c4616.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4618.property hlo hhi)))
  (joinChecks (lo := 4620) (mid := 4622) (hi := 4626)
  (fun n hlo hhi => selectedBlock_at c4620.property hlo hhi)
  (joinChecks (lo := 4622) (mid := 4624) (hi := 4626)
  (fun n hlo hhi => selectedBlock_at c4622.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4624.property hlo hhi))))
  (joinChecks (lo := 4626) (mid := 4632) (hi := 4638)
  (joinChecks (lo := 4626) (mid := 4628) (hi := 4632)
  (fun n hlo hhi => selectedBlock_at c4626.property hlo hhi)
  (joinChecks (lo := 4628) (mid := 4630) (hi := 4632)
  (fun n hlo hhi => selectedBlock_at c4628.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4630.property hlo hhi)))
  (joinChecks (lo := 4632) (mid := 4634) (hi := 4638)
  (fun n hlo hhi => selectedBlock_at c4632.property hlo hhi)
  (joinChecks (lo := 4634) (mid := 4636) (hi := 4638)
  (fun n hlo hhi => selectedBlock_at c4634.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4636.property hlo hhi)))))))
  (joinChecks (lo := 4638) (mid := 4684) (hi := 4730)
  (joinChecks (lo := 4638) (mid := 4660) (hi := 4684)
  (joinChecks (lo := 4638) (mid := 4648) (hi := 4660)
  (joinChecks (lo := 4638) (mid := 4642) (hi := 4648)
  (joinChecks (lo := 4638) (mid := 4640) (hi := 4642)
  (fun n hlo hhi => selectedBlock_at c4638.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4640.property hlo hhi))
  (joinChecks (lo := 4642) (mid := 4644) (hi := 4648)
  (fun n hlo hhi => selectedBlock_at c4642.property hlo hhi)
  (joinChecks (lo := 4644) (mid := 4646) (hi := 4648)
  (fun n hlo hhi => selectedBlock_at c4644.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4646.property hlo hhi))))
  (joinChecks (lo := 4648) (mid := 4654) (hi := 4660)
  (joinChecks (lo := 4648) (mid := 4650) (hi := 4654)
  (fun n hlo hhi => selectedBlock_at c4648.property hlo hhi)
  (joinChecks (lo := 4650) (mid := 4652) (hi := 4654)
  (fun n hlo hhi => selectedBlock_at c4650.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4652.property hlo hhi)))
  (joinChecks (lo := 4654) (mid := 4656) (hi := 4660)
  (fun n hlo hhi => selectedBlock_at c4654.property hlo hhi)
  (joinChecks (lo := 4656) (mid := 4658) (hi := 4660)
  (fun n hlo hhi => selectedBlock_at c4656.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4658.property hlo hhi)))))
  (joinChecks (lo := 4660) (mid := 4672) (hi := 4684)
  (joinChecks (lo := 4660) (mid := 4666) (hi := 4672)
  (joinChecks (lo := 4660) (mid := 4662) (hi := 4666)
  (fun n hlo hhi => selectedBlock_at c4660.property hlo hhi)
  (joinChecks (lo := 4662) (mid := 4664) (hi := 4666)
  (fun n hlo hhi => selectedBlock_at c4662.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4664.property hlo hhi)))
  (joinChecks (lo := 4666) (mid := 4668) (hi := 4672)
  (fun n hlo hhi => selectedBlock_at c4666.property hlo hhi)
  (joinChecks (lo := 4668) (mid := 4670) (hi := 4672)
  (fun n hlo hhi => selectedBlock_at c4668.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4670.property hlo hhi))))
  (joinChecks (lo := 4672) (mid := 4678) (hi := 4684)
  (joinChecks (lo := 4672) (mid := 4674) (hi := 4678)
  (fun n hlo hhi => selectedBlock_at c4672.property hlo hhi)
  (joinChecks (lo := 4674) (mid := 4676) (hi := 4678)
  (fun n hlo hhi => selectedBlock_at c4674.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4676.property hlo hhi)))
  (joinChecks (lo := 4678) (mid := 4680) (hi := 4684)
  (fun n hlo hhi => selectedBlock_at c4678.property hlo hhi)
  (joinChecks (lo := 4680) (mid := 4682) (hi := 4684)
  (fun n hlo hhi => selectedBlock_at c4680.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4682.property hlo hhi))))))
  (joinChecks (lo := 4684) (mid := 4706) (hi := 4730)
  (joinChecks (lo := 4684) (mid := 4694) (hi := 4706)
  (joinChecks (lo := 4684) (mid := 4688) (hi := 4694)
  (joinChecks (lo := 4684) (mid := 4686) (hi := 4688)
  (fun n hlo hhi => selectedBlock_at c4684.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4686.property hlo hhi))
  (joinChecks (lo := 4688) (mid := 4690) (hi := 4694)
  (fun n hlo hhi => selectedBlock_at c4688.property hlo hhi)
  (joinChecks (lo := 4690) (mid := 4692) (hi := 4694)
  (fun n hlo hhi => selectedBlock_at c4690.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4692.property hlo hhi))))
  (joinChecks (lo := 4694) (mid := 4700) (hi := 4706)
  (joinChecks (lo := 4694) (mid := 4696) (hi := 4700)
  (fun n hlo hhi => selectedBlock_at c4694.property hlo hhi)
  (joinChecks (lo := 4696) (mid := 4698) (hi := 4700)
  (fun n hlo hhi => selectedBlock_at c4696.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4698.property hlo hhi)))
  (joinChecks (lo := 4700) (mid := 4702) (hi := 4706)
  (fun n hlo hhi => selectedBlock_at c4700.property hlo hhi)
  (joinChecks (lo := 4702) (mid := 4704) (hi := 4706)
  (fun n hlo hhi => selectedBlock_at c4702.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4704.property hlo hhi)))))
  (joinChecks (lo := 4706) (mid := 4718) (hi := 4730)
  (joinChecks (lo := 4706) (mid := 4712) (hi := 4718)
  (joinChecks (lo := 4706) (mid := 4708) (hi := 4712)
  (fun n hlo hhi => selectedBlock_at c4706.property hlo hhi)
  (joinChecks (lo := 4708) (mid := 4710) (hi := 4712)
  (fun n hlo hhi => selectedBlock_at c4708.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4710.property hlo hhi)))
  (joinChecks (lo := 4712) (mid := 4714) (hi := 4718)
  (fun n hlo hhi => selectedBlock_at c4712.property hlo hhi)
  (joinChecks (lo := 4714) (mid := 4716) (hi := 4718)
  (fun n hlo hhi => selectedBlock_at c4714.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4716.property hlo hhi))))
  (joinChecks (lo := 4718) (mid := 4724) (hi := 4730)
  (joinChecks (lo := 4718) (mid := 4720) (hi := 4724)
  (fun n hlo hhi => selectedBlock_at c4718.property hlo hhi)
  (joinChecks (lo := 4720) (mid := 4722) (hi := 4724)
  (fun n hlo hhi => selectedBlock_at c4720.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4722.property hlo hhi)))
  (joinChecks (lo := 4724) (mid := 4726) (hi := 4730)
  (fun n hlo hhi => selectedBlock_at c4724.property hlo hhi)
  (joinChecks (lo := 4726) (mid := 4728) (hi := 4730)
  (fun n hlo hhi => selectedBlock_at c4726.property hlo hhi)
  (fun n hlo hhi => selectedBlock_at c4728.property hlo hhi))))))))))

end UltraScoutPenta.Coprime

theorem OMA.solution : OMA.R_oeis_a344146_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro n hlo hhi heven
  have hrow := UltraScoutPenta.Coprime.verifiedRows n (by omega) (by omega)
  have hmem := UltraScoutPenta.Coprime.selected_schedule_member heven
  have h := UltraScoutPenta.Coprime.selectedRow_sound (n := n) (j := n / 2)
    UltraScoutPenta.Coprime.Twofold.benchmark_dilation_bit UltraScoutPenta.Coprime.benchmark_dilation_bit (by omega) (by omega) (by omega) hrow hmem
  exact h
