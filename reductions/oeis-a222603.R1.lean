import OMAStatements.S_oeis_a222603

open Function

namespace OMA.R_oeis_a222603_R1

open OMA.S_oeis_a222603

private theorem practical_one : IsPractical 1 := by
  refine ⟨by decide, ?_⟩
  intro m hm
  have hm' : m = 0 ∨ m = 1 := by omega
  rcases hm' with rfl | rfl
  · exact ⟨∅, Finset.empty_subset _, by simp⟩
  · exact ⟨{1}, by simp, by simp⟩

private theorem practical_double {n : ℕ} (hn : IsPractical n) : IsPractical (2*n) := by
  classical
  have hn0 := hn.1
  refine ⟨by omega, ?_⟩
  intro m hm
  obtain ⟨s, hs, hsum⟩ := hn.2 (m / 2) (by omega)
  let t := s.image (fun d => 2*d)
  have hsubset : t ⊆ (2*n).divisors := by
    intro d hd
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨k, hk⟩ := (Nat.mem_divisors.mp (hs hj)).1
    refine Nat.mem_divisors.mpr ⟨⟨k, ?_⟩, by omega⟩
    rw [hk, Nat.mul_assoc]
  have htsum : t.sum id = 2*(m/2) := by
    change (s.image (fun d => 2*d)).sum id = _
    rw [Finset.sum_image (by intro x _ y _ hxy; change 2*x = 2*y at hxy; omega)]
    simpa only [id_eq, Finset.mul_sum] using congrArg (fun k : ℕ => 2*k) hsum
  have h1 : 1 ∉ t := by
    intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    omega
  by_cases heven : m % 2 = 0
  · exact ⟨t, hsubset, by omega⟩
  · refine ⟨insert 1 t, ?_, ?_⟩
    · exact Finset.insert_subset_iff.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩, hsubset⟩
    · rw [Finset.sum_insert h1, id_eq, htsum]
      omega

private theorem successor_spec {p : ℕ} (hp : IsPractical p) :
    p < h p ∧ IsPractical (h p) ∧ h p ≤ 2*p := by
  have hp0 := hp.1
  have hm : 2*p ∈ {q | p < q ∧ IsPractical q ∧ ∃ r, IsPractical r ∧
      q + r = 2*(p+1)} := by
    refine ⟨by omega, practical_double hp, 2, practical_double practical_one, by omega⟩
  have hh := Nat.sInf_mem ⟨2*p, hm⟩
  exact ⟨hh.1, hh.2.1, Nat.sInf_le hm⟩

private theorem reach_successor {p : ℕ} (hp : IsPractical p) : H.Reachable p (h p) := by
  apply SimpleGraph.Adj.reachable
  change p ≠ h p ∧ ((IsPractical p ∧ IsPractical (h p) ∧ p < h p ∧ h p = h p) ∨ _)
  have hh := successor_spec hp
  exact ⟨hh.1.ne, Or.inl ⟨hp, hh.2.1, hh.1, rfl⟩⟩

private theorem practical_iterate {p : ℕ} (hp : IsPractical p) (k : ℕ) :
    IsPractical ((h^[k]) p) := by
  induction k with
  | zero => exact hp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (successor_spec ih).2.1

private theorem reach_iterate {p : ℕ} (hp : IsPractical p) (k : ℕ) :
    H.Reachable p ((h^[k]) p) := by
  induction k with
  | zero => exact SimpleGraph.Reachable.refl p
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (reach_successor (practical_iterate hp k))

private def SingletonCut (B : ℕ) : Prop :=
  ∃ c, IsPractical c ∧ c ≤ B ∧ B < h c ∧
    ∀ p, IsPractical p → p ≤ B → B < h p → p = c

private theorem iterate_passes_crossing {B c p : ℕ}
    (only : ∀ x, IsPractical x → x ≤ B → B < h x → x = c)
    (hp : IsPractical p) (hB : p ≤ B) :
    ∃ k, (h^[k]) p = h c := by
  suffices event : ∀ d p : ℕ, B - p = d → IsPractical p → p ≤ B →
      ∃ k, (h^[k]) p = h c by
    exact event (B-p) p rfl hp hB
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro x hx hpx hxB
    by_cases hcross : B < h x
    · have he := only x hpx hxB hcross
      exact ⟨1, by simp [he]⟩
    · obtain ⟨hlt, hpr, _⟩ := successor_spec hpx
      obtain ⟨k, hk⟩ := ih (B - h x) (by omega) (h x) rfl hpr (by omega)
      exact ⟨k+1, by simpa only [Function.iterate_succ_apply] using hk⟩

private theorem all_below_reach_crossing {B : ℕ} (hB : SingletonCut B) :
    ∃ c, IsPractical c ∧ c ≤ B ∧ B < h c ∧
      ∀ p, IsPractical p → p ≤ B → H.Reachable p (h c) := by
  obtain ⟨c, hpc, hcB, hcross, huniq⟩ := hB
  refine ⟨c, hpc, hcB, hcross, ?_⟩
  intro p hp hpB
  obtain ⟨k, hk⟩ := iterate_passes_crossing huniq hp hpB
  simpa only [hk] using reach_iterate hp k

private theorem connected_of_unbounded_singleton_cuts
    (hcuts : ∀ N : ℕ, ∃ B, N ≤ B ∧ SingletonCut B) :
    type_of% @OMA.S_oeis_a222603.main := by
  intro p q hp hq
  obtain ⟨B, hB, hsingleton⟩ := hcuts (max p q)
  obtain ⟨c, _, _, _, hreach⟩ := all_below_reach_crossing hsingleton
  exact (hreach p hp ((le_max_left p q).trans hB)).trans
    (hreach q hq ((le_max_right p q).trans hB)).symm


/-- A uniform upper bound that localizes all sufficiently large crossing tails. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ p, N ≤ p → IsPractical p → 3 * h p ≤ 4 * p

/-- Arbitrarily large cuts have a single crossing tail in their top quarter. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ B, M ≤ B ∧
    ∃! p : ℕ, IsPractical p ∧ 3 * B < 4 * p ∧ p ≤ B ∧ B < h p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a222603.main := by
  rintro ⟨N, hslow⟩ hwindows
  apply connected_of_unbounded_singleton_cuts
  intro M
  obtain ⟨B, hMB, c, ⟨hpc, _, hcB, hBhc⟩, huniq⟩ := hwindows (max M (2*N))
  have hNB : 2 * N ≤ B := (le_max_right M (2*N)).trans hMB
  refine ⟨B, (le_max_left M (2*N)).trans hMB, c, hpc, hcB, hBhc, ?_⟩
  intro p hp hpB hBhp
  have hpN : N ≤ p := by
    have hpbound := (successor_spec hp).2.2
    omega
  have hwindow : 3 * B < 4 * p := by
    have hbounded := hslow p hpN hp
    omega
  exact huniq p ⟨hp, hwindow, hpB, hBhp⟩

end OMA.R_oeis_a222603_R1

