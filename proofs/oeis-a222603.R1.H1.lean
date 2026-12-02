import OMAReductions.R_oeis_a222603_R1

namespace UltraScout.A222603

open OMA.S_oeis_a222603

private theorem practical_represent_lt_double {n r : ℕ} (hn : IsPractical n)
    (hr : r < 2 * n) :
    ∃ s : Finset ℕ, s ⊆ n.divisors ∧ s.sum id = r := by
  by_cases hsmall : r ≤ n
  · exact hn.2 r hsmall
  · obtain ⟨s, hs, hsum⟩ := hn.2 (r - n) (by omega)
    have hnot : n ∉ s := by
      intro hmem
      have hle : n ≤ s.sum id := Finset.single_le_sum
        (f := id) (fun d _ => Nat.zero_le d) hmem
      omega
    refine ⟨insert n s, ?_, ?_⟩
    · exact Finset.insert_subset_iff.mpr ⟨Nat.mem_divisors_self n hn.1.ne', hs⟩
    · rw [Finset.sum_insert hnot, hsum, id_eq]
      omega

/-- A practical number remains practical after multiplication by any positive integer
at most twice itself. -/
theorem practical_mul_le_double {n t : ℕ} (hn : IsPractical n)
    (ht : 0 < t) (hle : t ≤ 2 * n) : IsPractical (n*t) := by
  classical
  have hpos := Nat.mul_pos hn.1 ht
  refine ⟨hpos, ?_⟩
  intro m hm
  have hq : m / t ≤ n := Nat.div_le_of_le_mul (by simpa only [Nat.mul_comm n t] using hm)
  obtain ⟨q, hqsub, hqsum⟩ := hn.2 (m/t) hq
  have hr := Nat.mod_lt m ht
  obtain ⟨r, hrsub, hrsum⟩ := practical_represent_lt_double hn (hr.trans_le hle)
  refine ⟨r ∪ q.image (fun d => t*d), ?_, ?_⟩
  · intro d hd
    rcases Finset.mem_union.mp hd with hdr | hdq
    · exact Nat.mem_divisors.mpr ⟨Dvd.dvd.mul_right (Nat.dvd_of_mem_divisors (hrsub hdr)) t,
        hpos.ne'⟩
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hdq
      apply Nat.mem_divisors.mpr
      refine ⟨?_, hpos.ne'⟩
      rw [Nat.mul_comm n t]
      exact Nat.mul_dvd_mul_left t (Nat.dvd_of_mem_divisors (hqsub he))
  · have hdisj : Disjoint r (q.image (fun d => t*d)) := by
      rw [Finset.disjoint_left]
      intro d hdr hdq
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hdq
      have hbelow : t * e ≤ r.sum id := Finset.single_le_sum
        (f := id) (fun d _ => Nat.zero_le d) hdr
      have habove := Nat.le_mul_of_pos_right t (Nat.pos_of_mem_divisors (hqsub he))
      omega
    have hmuls : (q.image (fun d => t*d)).sum id = t*(m/t) := by
      rw [Finset.sum_image (by
        intro x _ y _ hxy
        exact Nat.eq_of_mul_eq_mul_left ht hxy)]
      simpa only [id_eq, Finset.mul_sum] using congrArg (fun k : ℕ => t*k) hqsum
    rw [Finset.sum_union hdisj, hrsum, hmuls]
    exact Nat.mod_add_div m t

end UltraScout.A222603

namespace UltraScout.A222603

open OMA.S_oeis_a222603

private def aHalf : ℕ → ℕ
  | 0 => 128
  | 1 => 160
  | 2 => 200
  | 3 => 250
  | n+4 => 2 * aHalf n

private def bHalf : ℕ → ℕ
  | 0 => 6561
  | 1 => 7203
  | 2 => 9261
  | 3 => 11907
  | 4 => 15309
  | n+5 => 3 * bHalf n

private def scaleA (n : ℕ) := 2 * aHalf n
private def scaleB (n : ℕ) := 2 * bHalf n

private theorem scaleA_rec (n : ℕ) : scaleA (n+4) = 2 * scaleA n := by
  simp only [scaleA, aHalf]

private theorem scaleB_rec (n : ℕ) : scaleB (n+5) = 3 * scaleB n := by
  simp only [scaleB, bHalf]
  ring

private theorem stepA (n : ℕ) : scaleA n < scaleA (n+1) ∧
    4 * scaleA (n+1) ≤ 5 * scaleA n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | k+4 =>
      obtain ⟨hlt, hle⟩ := ih k (by omega)
      have hs : k + 4 + 1 = k + 1 + 4 := by omega
      rw [hs, scaleA_rec k, scaleA_rec (k+1)]
      omega

private theorem stepB (n : ℕ) : scaleB n < scaleB (n+1) ∧
    7 * scaleB (n+1) ≤ 9 * scaleB n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | 4 => decide
    | k+5 =>
      obtain ⟨hlt, hle⟩ := ih k (by omega)
      have hs : k + 5 + 1 = k + 1 + 5 := by omega
      rw [hs, scaleB_rec k, scaleB_rec (k+1)]
      omega

private theorem exists_predecessor {f : ℕ → ℕ} (h0 : 0 < f 0)
    (hs : ∀ n, f n < f (n+1)) {x : ℕ} (hx : 3 * f 0 ^ 2 < 2*x) :
    ∃ j, 3 * f j ^ 2 < 2 * x ∧ 2*x ≤ 3 * f (j+1) ^ 2 := by
  have hl (n : ℕ) : n+1 ≤ f n := by
    induction n with
    | zero => omega
    | succ n ih =>
      have hn := hs n
      omega
  have he : ∃ n, 2*x ≤ 3 * f n ^ 2 := by
    refine ⟨x, ?_⟩
    have hx1 := hl x
    have hsquare : f x ≤ f x ^ 2 := by
      rw [pow_two]
      exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  classical
  have hmin := Nat.find_spec he
  cases h : Nat.find he with
  | zero =>
    rw [h] at hmin
    omega
  | succ j =>
    refine ⟨j, ?_, by simpa only [h] using hmin⟩
    have hlt : j < Nat.find he := by rw [h]; omega
    exact lt_of_not_ge (Nat.find_min he hlt)

private theorem upper_product {x a b a' b' : ℕ} (ha : 3*a^2 < 2*x)
    (hb : 3*b^2 < 2*x) (ha' : 4*a' ≤ 5*a) (hb' : 7*b' ≤ 9*b) :
    14*a'*b' < 15*x := by
  have hprod : 28*(a'*b') ≤ 45*(a*b) := by
    simpa only [show 4*a'*(7*b') = 28*(a'*b') by ring,
      show 5*a*(9*b) = 45*(a*b) by ring] using Nat.mul_le_mul ha' hb'
  have hsq : 2*(a*b) ≤ a^2+b^2 := by
    simpa only [Nat.mul_assoc] using two_mul_le_add_sq a b
  rw [Nat.mul_assoc]
  omega

private theorem practical_one : IsPractical 1 := by
  refine ⟨by decide, ?_⟩
  intro m hm
  have hm' : m = 0 ∨ m = 1 := by omega
  rcases hm' with rfl | rfl
  · exact ⟨∅, Finset.empty_subset _, by simp⟩
  · exact ⟨{1}, by simp, by simp⟩

private theorem practical_power_mul {n k : ℕ} (hn : IsPractical n)
    (hk : 0 < k) (hkn : k ≤ 2*n) (j : ℕ) : IsPractical (n*k^j) := by
  induction j with
  | zero => simpa using hn
  | succ j ih =>
    have hnle : n ≤ n*k^j := Nat.le_mul_of_pos_right _ (pow_pos hk _)
    rw [pow_succ, ← Nat.mul_assoc]
    exact practical_mul_le_double ih hk (by omega)

private theorem practical_two_pow (j : ℕ) : IsPractical (2^j) := by
  simpa using practical_power_mul practical_one (by decide : 0 < 2) (by decide) j

private theorem a_practical (n : ℕ) : IsPractical (scaleA n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact practical_two_pow 8
    | 1 => exact practical_power_mul (practical_two_pow 6) (show 0 < 5 by decide) (by decide) 1
    | 2 => exact practical_power_mul (practical_two_pow 4) (show 0 < 5 by decide) (by decide) 2
    | 3 => exact practical_power_mul (practical_two_pow 2) (show 0 < 5 by decide) (by decide) 3
    | k+4 =>
      rw [scaleA_rec, Nat.mul_comm]
      have hk := ih k (by omega)
      have hp := hk.1
      exact practical_mul_le_double hk (by decide) (by omega)

private theorem practical_two_times_three_pow (j : ℕ) : IsPractical (2*3^j) :=
  practical_power_mul (practical_two_pow 1) (by decide) (by decide) j

private theorem b_practical (n : ℕ) : IsPractical (scaleB n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact practical_two_times_three_pow 8
    | 1 => exact practical_power_mul (practical_two_times_three_pow 1) (show 0 < 7 by decide) (by decide) 4
    | 2 => exact practical_power_mul (practical_two_times_three_pow 3) (show 0 < 7 by decide) (by decide) 3
    | 3 => exact practical_power_mul (practical_two_times_three_pow 5) (show 0 < 7 by decide) (by decide) 2
    | 4 => exact practical_power_mul (practical_two_times_three_pow 7) (show 0 < 7 by decide) (by decide) 1
    | k+5 =>
      rw [scaleB_rec, Nat.mul_comm]
      have hk := ih k (by omega)
      have hp : 2 ≤ scaleB k := by
        have hp := hk.1
        unfold scaleB at *
        omega
      exact practical_mul_le_double hk (by decide) (by omega)

private theorem b_coprime (n : ℕ) : (Nat.Coprime 2 (bHalf n)) ∧ (Nat.Coprime 5 (bHalf n)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | 4 => decide
    | k+5 =>
      obtain ⟨h2, h5⟩ := ih k (by omega)
      rw [bHalf]
      exact ⟨Nat.Coprime.mul_right (by decide) h2, Nat.Coprime.mul_right (by decide) h5⟩

private theorem halves_coprime (a b : ℕ) : Nat.Coprime (aHalf a) (bHalf b) := by
  obtain ⟨h2, h5⟩ := b_coprime b
  induction a using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact h2.pow_left 7
    | 1 => exact (h2.pow_left 5).mul_left h5
    | 2 => exact (h2.pow_left 3).mul_left (h5.pow_left 2)
    | 3 => exact h2.mul_left (h5.pow_left 3)
    | k+4 => rw [aHalf]; exact h2.mul_left (ih k (by omega))

/-- Two practical scales with coprime halves, squared lower bounds, and a joint upper bound. -/
theorem practical_scales (x : ℕ) (hx : 2^28 ≤ x) :
    ∃ A B : ℕ, IsPractical A ∧ IsPractical B ∧ Nat.gcd A B = 2 ∧
      2*x ≤ 3*A^2 ∧ 2*x ≤ 3*B^2 ∧ 14*A*B < 15*x := by
  obtain ⟨i, hpreA, hA⟩ := exists_predecessor (f := scaleA) (by decide)
    (fun n => (stepA n).1) (show 3 * scaleA 0 ^ 2 < 2*x by
      have ha : 3 * scaleA 0 ^ 2 = 196608 := by decide
      rw [ha]
      omega)
  obtain ⟨j, hpreB, hB⟩ := exists_predecessor (f := scaleB) (by decide)
    (fun n => (stepB n).1) (show 3 * scaleB 0 ^ 2 < 2*x by
      have hb : 3 * scaleB 0 ^ 2 = 516560652 := by decide
      rw [hb]
      omega)
  refine ⟨scaleA (i+1), scaleB (j+1), a_practical _, b_practical _, ?_, hA, hB, ?_⟩
  · rw [scaleA, scaleB, Nat.gcd_mul_left, (halves_coprime (i+1) (j+1)).gcd_eq_one]
  · exact upper_product hpreA hpreB (stepA i).2 (stepB j).2

end UltraScout.A222603

namespace A222603CRTWindow

theorem exists_pair {x A B : ℕ} (hx : 2^28 ≤ x)
    (hA : 0 < A) (hB : 0 < B) (hg : A.gcd B = 2)
    (ha : 2*x ≤ 3*A^2) (hb : 2*x ≤ 3*B^2) (hab : 14*A*B < 15*x) :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ A ∣ q ∧ B ∣ r ∧ q+r = 2*x ∧
      q ≤ 2*A^2 ∧ r ≤ 2*B^2 ∧ 3*max q r ≤ 4*(x-1) := by
  have hmod : 0 ≡ 2*x [MOD A.gcd B] := by rw [hg]; simp [Nat.ModEq]
  obtain ⟨k, hkA, hkB⟩ := Nat.chineseRemainder' hmod
  let L := A.lcm B
  have hL : 0 < L := Nat.lcm_pos hA hB
  have hAB : 2*L = A*B := by simpa [L, hg] using Nat.gcd_mul_lcm A B
  have hkAd : A ∣ k := by
    apply Nat.dvd_of_mod_eq_zero
    simpa [Nat.ModEq] using hkA
  let l : ℤ := L
  let a : ℤ := A
  let b : ℤ := B
  let t : ℤ := x
  let w : ℤ := (t-k)%l
  have hl : 0 < l := by dsimp [l]; exact_mod_cast hL
  have hw0 : 0 ≤ w := Int.emod_nonneg _ (ne_of_gt hl)
  have hw1 : w < l := Int.emod_lt_of_pos _ hl
  have he : w + l*((t-k)/l) = t-k := Int.emod_add_mul_ediv _ _
  let z := (t-k)/l + if 2*w ≤ l then 0 else 1
  let Q : ℤ := k+l*z
  let R : ℤ := 2*t-Q
  have hwindow : 2*(Q-t) ≤ l ∧ 2*(t-Q) ≤ l := by
    dsimp [Q,z]
    rw [mul_add]
    split <;> rename_i h <;> simp only [mul_zero, mul_one] <;> omega
  have hLA : a ∣ l := by dsimp [a,l,L]; exact_mod_cast (Nat.dvd_lcm_left A B)
  have hLB : b ∣ l := by dsimp [b,l,L]; exact_mod_cast (Nat.dvd_lcm_right A B)
  have hQA : a ∣ Q := dvd_add (by dsimp [a]; exact_mod_cast hkAd) (dvd_mul_of_dvd_left hLA _)
  have hKB : b ∣ 2*t-(k:ℤ) := by
    have h : (k:ℤ) ≡ ((2*x:ℕ):ℤ) [ZMOD b] := by dsimp [b]; exact_mod_cast hkB
    have hd := Int.modEq_iff_dvd.mp h
    simpa [t, Nat.cast_mul] using hd
  have hRB : b ∣ R := by
    have hh := dvd_sub hKB (dvd_mul_of_dvd_left hLB z)
    have eq : R = (2*t-k)-l*z := by dsimp [R,Q]; ring
    rw [eq]
    exact hh
  have hbound : 28*l < 15*t := by
    have hprod : (14:ℤ)*((A:ℤ)*B) < 15*t := by dsimp [t]; exact_mod_cast (show 14*(A*B)<15*x by simpa [mul_assoc] using hab)
    have heq : (2:ℤ)*l = (A:ℤ)*B := by dsimp [l]; exact_mod_cast hAB
    omega
  have ht : 12 ≤ t := by dsimp [t]; exact_mod_cast (show 12 ≤ x by norm_num at hx ⊢; omega)
  have hQA' : Q ≤ 2*(A:ℤ)^2 := by
    have h : 2*t ≤ 3*(A:ℤ)^2 := by dsimp [t]; exact_mod_cast ha
    omega
  have hRB' : R ≤ 2*(B:ℤ)^2 := by
    have h : 2*t ≤ 3*(B:ℤ)^2 := by dsimp [t]; exact_mod_cast hb
    dsimp only [R]
    omega
  have hQpos : 0 < Q := by omega
  have hRpos : 0 < R := by dsimp only [R]; omega
  have hmaxQ : 3*Q ≤ 4*(t-1) := by omega
  have hmaxR : 3*R ≤ 4*(t-1) := by dsimp only [R]; omega
  let q := Q.toNat
  let r := R.toNat
  have toQ : (q:ℤ) = Q := Int.toNat_of_nonneg hQpos.le
  have toR : (r:ℤ) = R := Int.toNat_of_nonneg hRpos.le
  have hsum : Q+R = 2*t := by dsimp [R]; ring
  refine ⟨q,r,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact_mod_cast (show (0:ℤ)<(q:ℤ) by rw [toQ]; exact hQpos)
  · exact_mod_cast (show (0:ℤ)<(r:ℤ) by rw [toR]; exact hRpos)
  · exact_mod_cast (show (A:ℤ) ∣ (q:ℤ) by rw [toQ]; exact hQA)
  · exact_mod_cast (show (B:ℤ) ∣ (r:ℤ) by rw [toR]; exact hRB)
  · exact_mod_cast (show (q:ℤ)+(r:ℤ)=2*(x:ℤ) by rw [toQ,toR]; exact hsum)
  · exact_mod_cast (show (q:ℤ) ≤ 2*(A:ℤ)^2 by rw [toQ]; exact hQA')
  · exact_mod_cast (show (r:ℤ) ≤ 2*(B:ℤ)^2 by rw [toR]; exact hRB')
  · have hx1 : (1:ℕ) ≤ x := by omega
    have hq : 3*q ≤ 4*(x-1) := by
      exact_mod_cast (show 3*(q:ℤ) ≤ 4*((x-1:ℕ):ℤ) by
        rw [toQ, Int.ofNat_sub hx1]; exact hmaxQ)
    have hr : 3*r ≤ 4*(x-1) := by
      exact_mod_cast (show 3*(r:ℤ) ≤ 4*((x-1:ℕ):ℤ) by
        rw [toR, Int.ofNat_sub hx1]; exact hmaxR)
    rcases le_total q r with h | h
    · simpa [max_eq_right h] using hr
    · simpa [max_eq_left h] using hq


end A222603CRTWindow

namespace UltraScout.A222603
open OMA.S_oeis_a222603

private theorem practical_multiple {d z : ℕ} (hd : IsPractical d) (hz : 0 < z)
    (hdiv : d ∣ z) (hle : z ≤ 2 * d ^ 2) : IsPractical z := by
  obtain ⟨k, rfl⟩ := hdiv
  have hk : 0 < k := by by_contra! h; simp [show k = 0 by omega] at hz
  have hkbound : k ≤ 2 * d := by
    by_contra! hh
    have hbad := Nat.mul_lt_mul_of_pos_left hh hd.1
    nlinarith
  exact practical_mul_le_double hd hk hkbound

theorem successor_bound {p : ℕ} (hp : 2 ^ 28 ≤ p + 1) : 3 * h p ≤ 4 * p := by
  obtain ⟨A, B, ha, hb, hg, ha2, hb2, hab⟩ := practical_scales (p+1) hp
  obtain ⟨q, r, hq, hr, hA, hB, heq, hq2, hr2, hmax⟩ :=
    A222603CRTWindow.exists_pair hp ha.1 hb.1 hg ha2 hb2 hab
  have pq := practical_multiple ha hq hA hq2
  have pr := practical_multiple hb hr hB hr2
  have hle : h p ≤ max q r := by
    apply Nat.sInf_le (s := {v : ℕ | p < v ∧ IsPractical v ∧ ∃ w, IsPractical w ∧ v + w = 2 * (p+1)})
    rcases le_total q r with H | H
    · rw [max_eq_right H]
      exact ⟨by omega, pr, q, pq, by omega⟩
    · rw [max_eq_left H]
      exact ⟨by omega, pq, r, pr, heq⟩
  omega

end UltraScout.A222603

theorem OMA.solution : OMA.R_oeis_a222603_R1.H1 := by
  refine ⟨2 ^ 28, ?_⟩
  intro p hp _
  exact UltraScout.A222603.successor_bound (by omega)
