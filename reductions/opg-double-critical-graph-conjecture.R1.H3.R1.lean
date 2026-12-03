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

namespace DoubleCriticalUniversalVertex

open SimpleGraph OMA.S_opg_double_critical_graph_conjecture

variable {V : Type} {G : SimpleGraph V}

private abbrev without (u : V) : Set V := ({u} : Set V)ᶜ

private abbrev withoutPair (u v : V) : Set V := ({u, v} : Set V)ᶜ

private theorem chromaticNumber_ne_top [Finite V] (G : SimpleGraph V) :
    G.chromaticNumber ≠ ⊤ := by
  classical
  let := Fintype.ofFinite V
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) G.colorable_of_fintype.chromaticNumber_le

/-- An optimal coloring of the remaining graph extends by a fresh color. Conversely,
the restriction of an optimal coloring omits the universal vertex's color. -/
theorem chromaticNumber_eq_induce_compl_singleton_add_one [Finite V] (u : V)
    (hu : ∀ v : V, v ≠ u → G.Adj u v) :
    G.chromaticNumber = (G.induce ({u} : Set V)ᶜ).chromaticNumber + 1 := by
  classical
  let H := G.induce (without u)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (chromaticNumber_ne_top H)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (chromaticNumber_ne_top G)
  change G.chromaticNumber = H.chromaticNumber + 1
  obtain ⟨c⟩ := chromaticNumber_le_iff_colorable.mp (le_of_eq hm.symm)
  obtain ⟨d⟩ := chromaticNumber_le_iff_colorable.mp (le_of_eq hn.symm)
  have hupper : G.Colorable (m + 1) := by
    let f (v : V) : Fin (m + 1) :=
      if hv : v = u then 0 else (c ⟨v, by simpa [without] using hv⟩).succ
    refine ⟨Coloring.mk f ?_⟩
    intro a b hab
    by_cases ha : a = u
    · have hb : b ≠ u := fun hb => hab.ne (ha.trans hb.symm)
      simpa [f, ha, hb] using (Fin.succ_ne_zero (c ⟨b, hb⟩)).symm
    · by_cases hb : b = u
      · simp [f, ha, hb]
      · simpa [f, ha, hb] using
          c.valid (show H.Adj ⟨a, by simpa [without] using ha⟩ ⟨b, by simpa [without] using hb⟩
                    from hab)
  have hlower : H.Colorable (n - 1) := by
    let C : H.Coloring (Finset.univ.erase (d u)) :=
      Coloring.mk
        (fun v => ⟨d v, by
          have hv : (v : V) ≠ u := v.property
          simpa using d.valid (hu v hv).symm⟩)
        (fun hab hcolor => d.valid hab (congrArg Subtype.val hcolor))
    simpa using C.colorable
  have n_pos : 0 < n := Nat.zero_lt_of_lt (d u).isLt
  have hupper' : n ≤ m + 1 := by
    have h := hupper.chromaticNumber_le
    rw [← hn] at h
    exact_mod_cast h
  have hlower' : m ≤ n - 1 := by
    have h := hlower.chromaticNumber_le
    rw [← hm] at h
    exact_mod_cast h
  rw [← hn, ← hm, ← ENat.natCast_one, ← ENat.natCast_add]
  exact_mod_cast (show n = m + 1 by omega)

/-- If all one-vertex deletions are colorable with fewer colors than the graph, the graph is
connected. A disconnected graph has each component contained in a one-vertex deletion. -/
theorem connected_of_vertex_deletion_colorable {n : ℕ} (hχ : (n : ℕ∞) < G.chromaticNumber)
    (hdelete : ∀ u : V, (G.induce ({u} : Set V)ᶜ).Colorable n) : G.Connected := by
  classical
  have hnonempty : Nonempty V := by
    by_contra h
    let : IsEmpty V := not_nonempty_iff.mp h
    simp [chromaticNumber_eq_zero_of_isEmpty] at hχ
  rw [connected_iff]
  refine ⟨?_, hnonempty⟩
  intro a b
  by_contra hab
  have hc : G.Colorable n := colorable_iff_forall_connectedComponent.mpr (fun C => by
    have restrict (u : V) (hu : u ∉ C.supp) : C.toSimpleGraph.Colorable n := by
      let f : C.toSimpleGraph →g G.induce (without u) :=
        ⟨fun v => ⟨v, by
          have hv : (v : V) ≠ u := fun h => hu (h ▸ v.property)
          simpa [without] using hv⟩, fun h => h⟩
      exact (hdelete u).of_hom f
    by_cases ha : a ∈ C.supp
    · exact restrict b (fun hb => hab (C.reachable_of_mem_supp ha hb))
    · exact restrict a ha)
  exact (not_le_of_gt hχ) hc.chromaticNumber_le

private def inducePreimageIso (G : SimpleGraph V) (s t : Set V) :
    (G.induce s).induce (Subtype.val ⁻¹' t) ≃g G.induce (s ∩ t) where
  toEquiv :=
    { toFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
      invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  map_rel_iff' := Iff.rfl

private theorem preimage_without {s : Set V} (a : s) :
    Subtype.val ⁻¹' without a.val = without a := by
  ext x
  simp [without, Subtype.ext_iff]

private theorem preimage_withoutPair {s : Set V} (a b : s) :
    Subtype.val ⁻¹' withoutPair a.val b.val = withoutPair a b := by
  ext x
  simp [withoutPair, Subtype.ext_iff]

private theorem without_inter (a b : V) : without a ∩ without b = withoutPair a b := by
  ext x
  simp [without, withoutPair]

private theorem eq_nat_sub_of_add_eq {χ : ℕ∞} {d k : ℕ}
    (h : χ + (d : ℕ∞) = (k : ℕ∞)) : χ = ((k - d : ℕ) : ℕ∞) := by
  have hfinite : χ ≠ ⊤ := by
    intro ht
    simp [ht] at h
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp hfinite
  rw [← hr] at h ⊢
  have hnat : r + d = k := by exact_mod_cast h
  rw [show r = k - d by omega]

/-- Deleting a universal vertex from a finite double-critical graph with at least two colors
leaves a double-critical graph with chromatic number one lower. -/
theorem doubleCritical_induce_compl_singleton_of_universal [Finite V] {k : ℕ}
    (hk : 2 ≤ k) (hG : IsDoubleCritical G) (hχ : G.chromaticNumber = (k : ℕ∞))
    (u : V) (hu : ∀ v : V, v ≠ u → G.Adj u v) :
    IsDoubleCritical (G.induce ({u} : Set V)ᶜ) ∧
      (G.induce ({u} : Set V)ᶜ).chromaticNumber = ((k - 1 : ℕ) : ℕ∞) := by
  let H := G.induce (without u)
  change IsDoubleCritical H ∧ H.chromaticNumber = ((k - 1 : ℕ) : ℕ∞)
  have hadd : H.chromaticNumber + 1 = (k : ℕ∞) :=
    (chromaticNumber_eq_induce_compl_singleton_add_one u hu).symm.trans hχ
  have hH : H.chromaticNumber = ((k - 1 : ℕ) : ℕ∞) :=
    eq_nat_sub_of_add_eq (d := 1) (by simpa using hadd)
  refine ⟨⟨?_, ?_⟩, hH⟩
  · apply connected_of_vertex_deletion_colorable (n := k - 2)
    · rw [hH, ENat.natCast_lt_natCast]
      omega
    · intro a
      have ha : a.val ≠ u := a.property
      have hed := hG.2 u a.val (hu _ ha)
      rw [hχ] at hed
      apply chromaticNumber_le_iff_colorable.mp
      change (H.induce (without a)).chromaticNumber ≤ ((k - 2 : ℕ) : ℕ∞)
      rw [← preimage_without, chromaticNumber_congr (inducePreimageIso G _ _), without_inter]
      exact le_of_eq (eq_nat_sub_of_add_eq (d := 2) (by simpa using hed))
  · intro a b hab
    let J := G.induce (withoutPair a.val b.val)
    have ha : a.val ≠ u := a.property
    have hb : b.val ≠ u := b.property
    let uJ : withoutPair a.val b.val :=
      ⟨u, by simpa [withoutPair] using And.intro ha.symm hb.symm⟩
    have huJ (v : withoutPair a.val b.val) (hv : v ≠ uJ) : J.Adj uJ v :=
      hu v (fun h => hv (Subtype.ext h))
    have hJ := chromaticNumber_eq_induce_compl_singleton_add_one uJ huJ
    change J.chromaticNumber = (J.induce (without uJ)).chromaticNumber + 1 at hJ
    have hswap : (H.induce (withoutPair a b)).chromaticNumber =
        (J.induce (without uJ)).chromaticNumber := by
      dsimp only [H, J]
      rw [← preimage_withoutPair, ← preimage_without,
        chromaticNumber_congr (inducePreimageIso G _ _),
        chromaticNumber_congr (inducePreimageIso G _ _)]
      have he : (without u ∩ withoutPair a.val b.val) =
          (withoutPair a.val b.val ∩ without u) := Set.inter_comm _ _
      exact congrArg (fun s => (G.induce s).chromaticNumber) he
    have hed : J.chromaticNumber + 2 = (k : ℕ∞) := (hG.2 a.val b.val hab).trans hχ
    rw [hJ, add_assoc, show (1 : ℕ∞) + 2 = (3 : ℕ) by decide] at hed
    have hk' : 3 ≤ k := by
      have hle : ((3 : ℕ) : ℕ∞) ≤ (k : ℕ∞) :=
        (le_add_of_nonneg_left zero_le).trans hed.le
      exact_mod_cast hle
    have htriple := eq_nat_sub_of_add_eq (d := 3) hed
    change (H.induce (withoutPair a b)).chromaticNumber + 2 = H.chromaticNumber
    rw [hswap, htriple, hH]
    exact_mod_cast (show k - 3 + 2 = k - 1 by omega)

end DoubleCriticalUniversalVertex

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

private theorem eq_top_of_universal_of_induce_compl_singleton {V : Type} {G : SimpleGraph V}
    {u : V} (hu : ∀ v : V, v ≠ u → G.Adj u v)
    (htop : G.induce ({u} : Set V)ᶜ = ⊤) : G = ⊤ := by
  classical
  ext a b
  rw [top_adj]
  refine ⟨Adj.ne, ?_⟩
  intro hab
  by_cases ha : a = u
  · subst a
    exact hu b hab.symm
  by_cases hb : b = u
  · subst b
    exact (hu a hab).symm
  have hne : (⟨a, ha⟩ : ↥(({u} : Set V)ᶜ)) ≠ ⟨b, hb⟩ :=
    fun h => hab (congrArg Subtype.val h)
  have hadj : (G.induce ({u} : Set V)ᶜ).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
    rwa [htop, top_adj]
  exact hadj

/-- Five-clique existence in the six-chromatic case. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsDoubleCritical G →
    G.chromaticNumber = 6 → ∃ s : Finset V, G.IsNClique 5 s

/-- At higher chromatic numbers, a graph with no near-clique or universal vertex must allow
    a one-color descent through an induced double-critical subgraph. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℕ), 7 ≤ k →
    IsDoubleCritical G → G.chromaticNumber = (k : ℕ∞) → G.CliqueFree (k - 1) →
    (¬ ∃ u : V, ∀ v : V, v ≠ u → G.Adj u v) →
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
      by_cases huniversal : ∃ u : V, ∀ v : V, v ≠ u → G.Adj u v
      · obtain ⟨u, hu⟩ := huniversal
        obtain ⟨hsd, hsχ⟩ :=
          DoubleCriticalUniversalVertex.doubleCritical_induce_compl_singleton_of_universal
            (by omega) hd hχ u hu
        classical
        have htop := ih (k - 1) (by omega) (by omega) _ (G.induce ({u} : Set V)ᶜ) hsd hsχ
        exact eq_top_of_universal_of_induce_compl_singleton hu htop
      by_cases hfree : G.CliqueFree (k - 1)
      · obtain ⟨s, hsd, hsχ⟩ := h2 V G k (by omega) hd hχ hfree huniversal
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
