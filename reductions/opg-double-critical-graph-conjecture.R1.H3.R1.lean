import OMAReductions.R_opg_double_critical_graph_conjecture_R1

/-!
The near-clique obstruction for double-critical graphs. The graph-theoretic result is
Kawarabayashi, Pedersen and Toft, *Double-Critical Graphs and Complete Minors*,
Proposition 3.1, arXiv:0810.3133, DOI 10.37236/359.
-/

namespace DoubleCriticalNearClique

open SimpleGraph OMA.S_opg_double_critical_graph_conjecture

variable {V : Type} {G : SimpleGraph V}

private theorem card_le_of_surviving_clique {u v : V} {s : Finset V} {r : ℕ}
    (hs : G.IsClique s) (hu : u ∉ s) (hv : v ∉ s)
    (hc : (G.induce ({u, v} : Set V)ᶜ).Colorable r) : s.card ≤ r := by
  let f (x : s) : {z : V // z ∈ ({u, v} : Set V)ᶜ} :=
    ⟨x, by
      have hu' : (x : V) ≠ u := fun h => hu (h ▸ x.property)
      have hv' : (x : V) ≠ v := fun h => hv (h ▸ x.property)
      simp [hu', hv']⟩
  have hf : Pairwise fun x y => (G.induce ({u, v} : Set V)ᶜ).Adj (f x) (f y) := by
    intro x y hxy
    exact hs x.property y.property (fun h => hxy (Subtype.ext h))
  simpa using hc.card_le_of_pairwise_adj f hf

private theorem eq_top_of_full_clique {k : ℕ} (hk : 2 ≤ k) (hc : G.Connected)
    (hdelete : ∀ ⦃u v : V⦄, G.Adj u v → (G.induce ({u, v} : Set V)ᶜ).Colorable (k - 2))
    {s : Finset V} (hs : G.IsNClique k s) : G = ⊤ := by
  classical
  have hall : ∀ x : V, x ∈ s := by
    intro x
    by_contra hx
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < s.card by rw [hs.card_eq]; omega)
    have hne : x ≠ z := fun h => hx (h.symm ▸ hz)
    let : Nontrivial V := ⟨⟨x, z, hne⟩⟩
    obtain ⟨y, hxy⟩ := hc.preconnected.exists_adj_of_nontrivial x
    have hsub : (↑(s.erase y) : Set V) ⊆ ↑s := fun _ h => Finset.mem_of_mem_erase h
    have hcard := card_le_of_surviving_clique (hs.isClique.subset hsub)
      (fun h => hx (Finset.mem_of_mem_erase h)) (Finset.notMem_erase y s) (hdelete hxy)
    by_cases hy : y ∈ s
    · have hs' := Finset.card_erase_add_one hy
      rw [hs.card_eq] at hs'
      omega
    · rw [Finset.erase_eq_of_notMem hy, hs.card_eq] at hcard
      omega
  ext x y
  rw [top_adj]
  exact ⟨G.ne_of_adj, fun h => hs.isClique (hall x) (hall y) h⟩

/-- An edge-endpoint color bound suffices for the near-clique obstruction. -/
theorem eq_top_of_near_clique_of_colorable_deletions {k : ℕ} (hk : 2 ≤ k)
    (hc : G.Connected) (hχ : G.chromaticNumber = (k : ℕ∞))
    (hdelete : ∀ ⦃u v : V⦄, G.Adj u v → (G.induce ({u, v} : Set V)ᶜ).Colorable (k - 2))
    {s : Finset V} (hs : G.IsNClique (k - 1) s) : G = ⊤ := by
  classical
  by_cases hfree : G.CliqueFree k
  · exfalso
    have outside {u v : V} (hu : u ∉ s) (hv : v ∉ s) (huv : G.Adj u v) : False := by
      have hcard := card_le_of_surviving_clique hs.isClique hu hv (hdelete huv)
      rw [hs.card_eq] at hcard
      omega
    have hsucc : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
    have exists_color (x : V) : ∃ y : s, ¬G.Adj x (y : V) := by
      obtain ⟨y, hy, hn⟩ := hs.exists_not_adj_of_cliqueFree_succ (hsucc.symm ▸ hfree) x
      exact ⟨⟨y, hy⟩, hn⟩
    let color (x : V) : s := if hx : x ∈ s then ⟨x, hx⟩ else (exists_color x).choose
    have hself {x : V} (hx : x ∈ s) : (color x : V) = x := by simp [color, hx]
    have hmiss (x : V) : ¬G.Adj x (color x : V) := by
      by_cases hx : x ∈ s
      · rw [hself hx]
        exact fun h => G.ne_of_adj h rfl
      · simpa [color, hx] using (exists_color x).choose_spec
    let C : G.Coloring s := Coloring.mk color (by
      intro u v huv heq
      by_cases hu : u ∈ s
      · have hcolor : (color v : V) = u := by rw [← heq, hself hu]
        exact hmiss v (by simpa only [hcolor] using huv.symm)
      · by_cases hv : v ∈ s
        · have hcolor : (color u : V) = v := by rw [heq, hself hv]
          exact hmiss u (by simpa only [hcolor] using huv)
        · exact outside hu hv huv)
    have hcolorable : G.Colorable (k - 1) := by simpa [hs.card_eq] using C.colorable
    have hle := hcolorable.chromaticNumber_le
    rw [hχ] at hle
    have hnat : k ≤ k - 1 := by exact_mod_cast hle
    omega
  · obtain ⟨t, ht⟩ := not_forall.mp hfree
    exact eq_top_of_full_clique hk hc hdelete (Classical.not_not.mp ht)

/-- The obstruction for the exact Open Problems Garden statement of double criticality. -/
theorem eq_top_of_near_clique {k : ℕ} (hk : 2 ≤ k) (hd : IsDoubleCritical G)
    (hχ : G.chromaticNumber = (k : ℕ∞)) {s : Finset V}
    (hs : G.IsNClique (k - 1) s) : G = ⊤ := by
  refine eq_top_of_near_clique_of_colorable_deletions hk hd.1 hχ ?_ hs
  intro u v huv
  have h := hd.2 u v huv
  rw [hχ] at h
  have hfinite : (G.induce ({u, v} : Set V)ᶜ).chromaticNumber ≠ ⊤ := by
    intro ht
    simp [ht] at h
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp hfinite
  rw [← hr] at h
  have heq : r + 2 = k := by exact_mod_cast h
  apply chromaticNumber_le_iff_colorable.mp
  rw [← hr, show r = k - 2 by omega]

end DoubleCriticalNearClique

namespace OMA.R_opg_double_critical_graph_conjecture_R1_H3_R1

open SimpleGraph OMA.S_opg_double_critical_graph_conjecture

private theorem clique_of_complete_induce {V : Type} {G : SimpleGraph V} {s : Finset V} {m : ℕ}
    (htop : G.induce (s : Set V) = ⊤) (hχ : (G.induce (s : Set V)).chromaticNumber = (m : ℕ∞)) :
    G.IsNClique m s := by
  classical
  have hsize : s.card = m := by
    have hcard : Fintype.card (s : Set V) = s.card :=
      (Fintype.card_congr s.equivToSet).symm.trans (Fintype.card_coe s)
    rw [htop, chromaticNumber_top, hcard] at hχ
    exact_mod_cast hχ
  refine ⟨?_, hsize⟩
  intro u hu v hv hne
  have huv : (⟨u, hu⟩ : (s : Set V)) ≠ ⟨v, hv⟩ := fun h => hne (congrArg Subtype.val h)
  have hadj : (G.induce (s : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
    rw [htop, top_adj]
    exact huv
  exact hadj

/-- Five-clique existence in the six-chromatic case. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsDoubleCritical G →
    G.chromaticNumber = 6 → ∃ s : Finset V, G.IsNClique 5 s

/-- At higher chromatic numbers, a graph with no near-clique must allow
    a one-color descent through an induced double-critical subgraph. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℕ), 7 ≤ k →
    IsDoubleCritical G → G.chromaticNumber = (k : ℕ∞) → G.CliqueFree (k - 1) →
    ∃ s : Finset V, IsDoubleCritical (G.induce (s : Set V)) ∧
      (G.induce (s : Set V)).chromaticNumber = ((k - 1 : ℕ) : ℕ∞)

theorem main : H1 → H2 → OMA.R_opg_double_critical_graph_conjecture_R1.H3 := by
  intro h1 h2
  have byChromaticNumber : ∀ (k : ℕ), 6 ≤ k →
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsDoubleCritical G →
        G.chromaticNumber = (k : ℕ∞) → G = ⊤ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk V _ G hd hχ
      by_cases hsix : k = 6
      · subst k
        obtain ⟨s, hs⟩ := h1 V G hd hχ
        exact DoubleCriticalNearClique.eq_top_of_near_clique (k := 6) (by decide) hd hχ hs
      by_cases hfree : G.CliqueFree (k - 1)
      · obtain ⟨s, hsd, hsχ⟩ := h2 V G k (by omega) hd hχ hfree
        have htop := ih (k - 1) (by omega) (by omega) _ (G.induce (s : Set V)) hsd hsχ
        exact (hfree s (clique_of_complete_induce (m := k - 1) htop hsχ)).elim
      · obtain ⟨s, hs⟩ := not_forall.mp hfree
        exact DoubleCriticalNearClique.eq_top_of_near_clique (by omega) hd hχ (Classical.not_not.mp hs)
  intro V _ G hd hχ
  have hf := ne_top_of_le_ne_top (ENat.natCast_ne_top _) G.colorable_of_fintype.chromaticNumber_le
  obtain ⟨k, hkeq⟩ := ENat.ne_top_iff_exists.mp hf
  rw [← hkeq] at hχ
  have hk : 6 ≤ k := by exact_mod_cast hχ
  exact byChromaticNumber k hk V G hd hkeq.symm

end OMA.R_opg_double_critical_graph_conjecture_R1_H3_R1
