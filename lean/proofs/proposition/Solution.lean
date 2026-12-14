import Target

open Finset SimpleGraph

/-!
Formalizes Proposition 3.4 of Hojin Chu and Shinya Fujita, Removable matchings
in cubic graphs (arXiv:2612.16664v1). The proof uses the cycle complement,
the spanning tree construction, and the exchange that separates leaves of
a tree minimizing their count in the graph after matching deletion.
-/

private theorem existsTreeThroughEdge {n : ℕ} {G : SimpleGraph (Fin n)}
    (connected : G.Connected) {f : Sym2 (Fin n)} (hf : f ∈ G.edgeSet) :
    ∃ T : SimpleGraph (Fin n), T ≤ G ∧ T.IsTree ∧ f ∈ T.edgeSet := by
  induction f using Sym2.inductionOn with
  | hf x y =>
    have adjacent := G.mem_edgeSet.mp hf
    have acyclic : (SimpleGraph.edge x y).IsAcyclic := by
      have unreachable : ¬ (⊥ : SimpleGraph (Fin n)).Reachable x y := by
        simpa using adjacent.ne
      simpa using (isAcyclic_bot (V := Fin n)).sup_edge_of_not_reachable unreachable
    obtain ⟨T, contains, subgraph, tree⟩ :=
      connected.exists_isTree_le_of_le_of_isAcyclic
        ((edge_le_iff (G := G)).2 (Or.inr adjacent)) acyclic
    exact ⟨T, subgraph, tree, edgeSet_mono contains (by simp [edgeSet_edge_of_ne adjacent.ne])⟩

private theorem leastLeafCount {n : ℕ} {G : SimpleGraph (Fin n)}
    (connected : G.Connected) {f : Sym2 (Fin n)} (hf : f ∈ G.edgeSet) :
    ∃ l, IsLeast
      {x | ∃ T : SimpleGraph (Fin n), T ≤ G ∧ T.IsTree ∧ f ∈ T.edgeSet ∧ x = graphLeafCount T}
      l := by
  classical
  obtain ⟨T, subgraph, tree, edge⟩ := existsTreeThroughEdge connected hf
  let P := fun x => ∃ T : SimpleGraph (Fin n), T ≤ G ∧ T.IsTree ∧
    f ∈ T.edgeSet ∧ x = graphLeafCount T
  have existsCount : ∃ x, P x := ⟨graphLeafCount T, T, subgraph, tree, edge, rfl⟩
  exact ⟨Nat.find existsCount, Nat.find_spec existsCount, fun _ hx => Nat.find_min' existsCount hx⟩

private theorem twiceCardMatching {n : ℕ} {G : SimpleGraph (Fin n)}
    {M : Finset (Sym2 (Fin n))} (matching : graphMatching G M) :
    (M.biUnion Sym2.toFinset).card = 2 * M.card := by
  classical
  have disj : (M : Set (Sym2 (Fin n))).PairwiseDisjoint Sym2.toFinset := by
    intro e he f hf different
    refine Finset.disjoint_left.mpr fun x hx hy => different ?_
    exact matching.2 e he f hf x (Sym2.mem_toFinset.mp hx) (Sym2.mem_toFinset.mp hy)
  rw [Finset.card_biUnion disj]
  calc
    (∑ e ∈ M, e.toFinset.card) = ∑ _e ∈ M, 2 :=
      sum_congr rfl fun e he => Sym2.card_toFinset_of_not_isDiag e
        (G.not_isDiag_of_mem_edgeSet (matching.1 he))
    _ = 2 * M.card := by simp [mul_comm]

private theorem cardMatching_le {n : ℕ} {G : SimpleGraph (Fin n)}
    {M : Finset (Sym2 (Fin n))} (matching : graphMatching G M) : M.card ≤ n / 2 := by
  have h : (M.biUnion Sym2.toFinset).card ≤ n := by
    simpa using Finset.card_le_univ (M.biUnion Sym2.toFinset)
  rw [twiceCardMatching matching] at h
  omega

private theorem oneConnected_iff {n : ℕ} (G : SimpleGraph (Fin n)) :
    graphKConnected G 1 ↔ 1 < n ∧ G.Connected := by
  have hu : (((∅ : Finset (Fin n)) : Set (Fin n))ᶜ) = Set.univ := by simp
  constructor
  · intro h
    refine ⟨h.1, G.induceUnivIso.connected_iff.mp ?_⟩
    rw [← hu]
    exact h.2 ∅ (by simp)
  · intro ⟨hn, h⟩
    refine ⟨hn, fun S hs => ?_⟩
    have empty : S = ∅ := card_eq_zero.mp (by omega)
    subst S
    rw [hu]
    exact G.induceUnivIso.connected_iff.mpr h

private theorem hamiltonMaximum {n : ℕ} {G : SimpleGraph (Fin n)}
    (cubic : graphCubic G) {f : Sym2 (Fin n)} (cycle : edgeHasHamiltonCycle G f) :
    removableMaximum G 1 f (n / 2) := by
  classical
  obtain ⟨v, p, hp, hfp⟩ := cycle
  let C := p.toSubgraph.spanningCoe
  let all := G.edgeSet.toFinset
  let core := C.edgeSet.toFinset
  let M := all \ core
  have hCG : C ≤ G := p.toSubgraph.spanningCoe_le
  have spanning : p.toSubgraph.IsSpanning := fun w =>
    p.mem_verts_toSubgraph.mpr (hp.mem_support w)
  have connected : C.Connected :=
    (p.toSubgraph.spanningCoeEquivCoeOfSpanning spanning).connected_iff.mpr
      p.toSubgraph_connected.coe
  have hdeg (w : Fin n) : G.degree w = 3 := by simpa using cubic w
  have hdegC (w : Fin n) : C.degree w = 2 := by
    have degree : (C.neighborSet w).ncard = 2 :=
      hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support w)
    simpa using degree
  have hn : 1 < n := by
    have bound := G.degree_lt_card_verts v
    simp [hdeg] at bound
    omega
  have subset : core ⊆ all := fun e he =>
    Set.mem_toFinset.mpr (edgeSet_mono hCG (Set.mem_toFinset.mp he))
  have incidences (A : SimpleGraph (Fin n)) (w : Fin n) :
      (A.edgeSet.toFinset.filter (w ∈ ·)).card = A.degree w := by
    simpa only [edgeFinset, A.incidenceFinset_eq_filter] using
      A.card_incidenceFinset_eq_degree w
  have oneIncidence (w : Fin n) : (M.filter (w ∈ ·)).card = 1 := by
    have h := card_sdiff_add_card_eq_card (filter_subset_filter (w ∈ ·) subset)
    have hd : all.filter (w ∈ ·) \ core.filter (w ∈ ·) = M.filter (w ∈ ·) := by
      ext e
      simp only [M, mem_sdiff, mem_filter]
      tauto
    rw [hd] at h
    change (M.filter (w ∈ ·)).card + _ = _ at h
    have a := incidences G w
    have b := incidences C w
    change (all.filter (w ∈ ·)).card = _ at a
    change (core.filter (w ∈ ·)).card = _ at b
    rw [hdeg] at a
    rw [hdegC] at b
    omega
  have isMatching : graphMatching G M := by
    refine ⟨fun e he => Set.mem_toFinset.mp (mem_sdiff.mp he).1, ?_⟩
    intro e he e' he' w hx hy
    exact card_le_one.mp (oneIncidence w).le e (mem_filter.mpr ⟨he,hx⟩)
      e' (mem_filter.mpr ⟨he',hy⟩)
  have remains : C ≤ G.deleteEdges (M : Set _) := by
    intro x y hxy
    refine deleteEdges_adj.mpr ⟨hCG hxy, fun removed => (mem_sdiff.mp removed).2 ?_⟩
    exact Set.mem_toFinset.mpr (C.mem_edgeSet.mpr hxy)
  have removable : graphRemovable G 1 M :=
    ⟨isMatching, (oneConnected_iff _).mpr ⟨hn, connected.mono remains⟩⟩
  have cover : M.biUnion Sym2.toFinset = (univ : Finset (Fin n)) := by
    ext w
    simp only [mem_univ, iff_true]
    have positive : 0 < (M.filter (w ∈ ·)).card := by rw [oneIncidence]; decide
    obtain ⟨e, he⟩ := card_pos.mp positive
    exact mem_biUnion.mpr ⟨e, (mem_filter.mp he).1, Sym2.mem_toFinset.mpr (mem_filter.mp he).2⟩
  have count : M.card = n / 2 := by
    have h := twiceCardMatching isMatching
    rw [cover] at h
    simp at h
    omega
  have keep : f ∉ M := by
    intro removed
    apply (mem_sdiff.mp removed).2
    apply Set.mem_toFinset.mpr
    rw [Subgraph.edgeSet_spanningCoe]
    exact p.mem_edges_toSubgraph.mpr hfp
  refine ⟨⟨M, removable, keep, count.symm⟩, ?_⟩
  rintro _ ⟨Q, legal, _, rfl⟩
  exact cardMatching_le legal.1

private theorem removableMatchingFromTree {n : ℕ} (G T : SimpleGraph (Fin n))
    (hG : graphCubic G) (hT : T.IsTree) (hTG : T ≤ G) :
    ∃ M : Finset (Sym2 (Fin n)), graphRemovable G 1 M ∧
      (∀ e ∈ M, e ∉ T.edgeSet) ∧
      M.card = n / 2 + 1 - graphLeafCount T := by
  classical
  let edges := G.edgeSet.toFinset
  let tree := T.edgeSet.toFinset
  let offTree := edges \ tree
  let leaves := Finset.univ.filter (fun v => (T.neighborSet v).ncard = 1)
  have hsub : tree ⊆ edges := by
    intro e he
    exact Set.mem_toFinset.mpr (edgeSet_mono hTG (Set.mem_toFinset.mp he))
  have htreeCard : tree.card + 1 = n := by
    simpa [tree, edgeFinset] using hT.card_edgeFinset
  have hdegrees : ∀ v, G.degree v = 3 := fun v => by simpa using hG v
  obtain ⟨v0⟩ := hT.connected.nonempty
  have hn : 3 < n := by
    simpa [hdegrees] using G.degree_lt_card_verts v0
  have hGcard : 2 * edges.card = 3 * n := by
    simpa [edges, edgeFinset, hdegrees, mul_comm] using G.sum_degrees_eq_twice_card_edges.symm
  have hTdeg (v : Fin n) : 0 < T.degree v := by
    let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨w, hw⟩ := exists_ne v
    exact (hT.connected v w).degree_pos_left hw.symm
  have hincCard (A : SimpleGraph (Fin n)) (v : Fin n) :
      ((A.edgeSet.toFinset).filter (v ∈ ·)).card = A.degree v := by
    simpa only [edgeFinset, A.incidenceFinset_eq_filter] using A.card_incidenceFinset_eq_degree v
  have hoffCard (v : Fin n) :
      (offTree.filter (v ∈ ·)).card + T.degree v = 3 := by
    have hs : tree.filter (v ∈ ·) ⊆ edges.filter (v ∈ ·) := filter_subset_filter _ hsub
    have h := card_sdiff_add_card_eq_card hs
    have he : edges.filter (v ∈ ·) \ tree.filter (v ∈ ·) = offTree.filter (v ∈ ·) := by
      ext e
      simp only [offTree, mem_filter, mem_sdiff]
      tauto
    rw [he, hincCard T, hincCard G, hdegrees] at h
    exact h
  have htwo (v : Fin n) : (offTree.filter (v ∈ ·)).card ≤ 2 := by
    have := hoffCard v
    have := hTdeg v
    omega
  have hleaf (v : Fin n) (hv : v ∈ leaves) : ∃ e ∈ offTree, v ∈ e := by
    have hd : T.degree v = 1 := by simpa [leaves] using hv
    have h := hoffCard v
    obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < (offTree.filter (v ∈ ·)).card)
    exact ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2⟩
  choose selected hselected hins using hleaf
  let drop := leaves.attach.image (fun v => selected v.val v.property)
  let available := offTree \ drop
  have hdrop : drop ⊆ offTree := by
    intro e he
    obtain ⟨v, -, rfl⟩ := mem_image.mp he
    exact hselected v.val v.property
  have hdropCard : drop.card ≤ leaves.card := by
    simpa [drop] using (card_image_le (s := leaves.attach)
      (f := fun v => selected v.val v.property))
  have havailableDegree (v : Fin n) : (available.filter (v ∈ ·)).card ≤ 1 := by
    have hs : available.filter (v ∈ ·) ⊆ offTree.filter (v ∈ ·) :=
      filter_subset_filter _ sdiff_subset
    by_cases hv : v ∈ leaves
    · have he : selected v hv ∈ offTree.filter (v ∈ ·) :=
        mem_filter.mpr ⟨hselected v hv, hins v hv⟩
      have he' : selected v hv ∉ available.filter (v ∈ ·) := by
        intro hin
        exact (mem_sdiff.mp (mem_filter.mp hin).1).2 (mem_image.mpr ⟨⟨v, hv⟩, by simp, rfl⟩)
      have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs, fun h => he' (h ▸ he)⟩)
      have := htwo v
      omega
    · have hd : T.degree v ≠ 1 := by simpa [leaves] using hv
      have hb := hTdeg v
      have hsum := hoffCard v
      have hcard := card_le_card hs
      omega
  have hk : n / 2 + 1 - leaves.card ≤ available.card := by
    have h₁ := card_sdiff_add_card_eq_card hsub
    have h₂ := card_sdiff_add_card_eq_card hdrop
    change available.card + drop.card = offTree.card at h₂
    change offTree.card + tree.card = edges.card at h₁
    omega
  obtain ⟨M, hM, hMcard⟩ := exists_subset_card_eq hk
  have hMoff : M ⊆ offTree := hM.trans sdiff_subset
  have hMtree : Disjoint M tree := disjoint_left.mpr fun e he ht => (mem_sdiff.mp (hMoff he)).2 ht
  refine ⟨M, ⟨⟨?_, ?_⟩, ?_⟩, fun e he ht => disjoint_left.mp hMtree he (Set.mem_toFinset.mpr ht), hMcard⟩
  · intro e he
    exact Set.mem_toFinset.mp (mem_sdiff.mp (hMoff he)).1
  · intro e he f hf v hev hfv
    exact card_le_one.mp (havailableDegree v)
      e (mem_filter.mpr ⟨hM he, hev⟩) f (mem_filter.mpr ⟨hM hf, hfv⟩)
  · have hconnected : (G.deleteEdges (M : Set _)).Connected := by
      refine hT.connected.mono (fun u v ht => deleteEdges_adj.mpr ⟨hTG ht, ?_⟩)
      exact fun hm => disjoint_left.mp hMtree hm (Set.mem_toFinset.mpr (T.mem_edgeSet.mpr ht))
    refine ⟨by omega, fun S hs => ?_⟩
    have he : S = ∅ := card_eq_zero.mp (by omega)
    subst S
    have hu : (((∅ : Finset (Fin n)) : Set (Fin n))ᶜ) = Set.univ := by simp
    rw [hu]
    exact (G.deleteEdges (M : Set _)).induceUnivIso.connected_iff.mpr hconnected

private theorem leafLower {n : ℕ} {G : SimpleGraph (Fin n)}
    (cubic : graphCubic G) {f : Sym2 (Fin n)} {l : ℕ}
    (least : IsLeast
      {x | ∃ T : SimpleGraph (Fin n), T ≤ G ∧ T.IsTree ∧ f ∈ T.edgeSet ∧
        x = graphLeafCount T} l) :
    ∃ M : Finset (Sym2 (Fin n)), graphRemovable G 1 M ∧
      f ∉ M ∧ M.card = n / 2 + 1 - l := by
  obtain ⟨T, subgraph, tree, through, count⟩ := least.1
  obtain ⟨M, legal, disjoint, matchCount⟩ := removableMatchingFromTree G T cubic tree subgraph
  exact ⟨M, legal, fun hm => disjoint f hm through,
    by rw [count, matchCount]⟩

private theorem boundedIncidences {n : ℕ} {G : SimpleGraph (Fin n)}
    {M : Finset (Sym2 (Fin n))} (matching : graphMatching G M) (w : Fin n) :
    (M.filter (w ∈ ·)).card ≤ 1 := by
  apply card_le_one.mpr
  intro e he f hf
  exact matching.2 e (mem_filter.mp he).1 f (mem_filter.mp hf).1 w
    (mem_filter.mp he).2 (mem_filter.mp hf).2

private theorem deleteMatching_degree {n : ℕ} {G : SimpleGraph (Fin n)}
    {M : Finset (Sym2 (Fin n))} (matching : graphMatching G M) (w : Fin n) :
    ((G.deleteEdges (M : Set _)).neighborSet w).ncard +
      (M.filter (w ∈ ·)).card = (G.neighborSet w).ncard := by
  classical
  let H := G.deleteEdges (M : Set _)
  have partition :
      (H.edgeFinset.filter (w ∈ ·)) ∪ (M.filter (w ∈ ·)) =
        G.edgeFinset.filter (w ∈ ·) := by
    ext e
    simp only [mem_union, mem_filter, mem_edgeFinset, H, edgeSet_deleteEdges, Set.mem_sdiff,
      Finset.mem_coe]
    constructor
    · rintro (h | h)
      · exact ⟨h.1.1,h.2⟩
      · exact ⟨matching.1 h.1,h.2⟩
    · rintro ⟨h,hw⟩
      by_cases he : e ∈ M
      · exact Or.inr ⟨he,hw⟩
      · exact Or.inl ⟨⟨h,he⟩,hw⟩
  have disj : Disjoint (H.edgeFinset.filter (w ∈ ·)) (M.filter (w ∈ ·)) := by
    apply Finset.disjoint_left.mpr
    intro e he hm
    have h := mem_edgeFinset.mp (mem_filter.mp he).1
    change e ∈ (G.deleteEdges (M : Set _)).edgeSet at h
    rw [edgeSet_deleteEdges] at h
    exact h.2 (mem_filter.mp hm).1
  have count := card_union_of_disjoint disj
  rw [partition, ← G.incidenceFinset_eq_filter, ← H.incidenceFinset_eq_filter] at count
  simpa [H] using count.symm

private theorem cubic_even {n : ℕ} {G : SimpleGraph (Fin n)} (cubic : graphCubic G) :
    2 * (n / 2) = n := by
  classical
  have degree (v : Fin n) : G.degree v = 3 := by simpa using cubic v
  have h := G.sum_degrees_eq_twice_card_edges
  simp [degree] at h
  omega

private theorem perfectRemovable_hasCycle {n : ℕ} {G : SimpleGraph (Fin n)}
    (cubic : graphCubic G) {f : Sym2 (Fin n)} {M : Finset (Sym2 (Fin n))}
    (fedge : f ∈ G.edgeSet) (remove : graphRemovable G 1 M) (keep : f ∉ M)
    (perfect : M.card = n / 2) : edgeHasHamiltonCycle G f := by
  classical
  let H := G.deleteEdges (M : Set _)
  have subgraph : H ≤ G := deleteEdges_le _
  have connected : H.Connected := ((oneConnected_iff _).mp remove.2).2
  have hfH : f ∈ H.edgeSet := by
    change f ∈ (G.deleteEdges (M : Set _)).edgeSet
    rw [edgeSet_deleteEdges]
    exact ⟨fedge,keep⟩
  have cover : M.biUnion Sym2.toFinset = (univ : Finset (Fin n)) := by
    apply eq_univ_of_card
    rw [twiceCardMatching remove.1, perfect, cubic_even cubic, Fintype.card_fin]
  have hdegree (w : Fin n) : (H.neighborSet w).ncard = 2 := by
    have hw : w ∈ M.biUnion Sym2.toFinset := by rw [cover]; exact mem_univ w
    obtain ⟨e,he,hw⟩ := mem_biUnion.mp hw
    have positive : 0 < (M.filter (w ∈ ·)).card :=
      card_pos.mpr ⟨e, mem_filter.mpr ⟨he,Sym2.mem_toFinset.mp hw⟩⟩
    have bound := boundedIncidences remove.1 w
    have sum := deleteMatching_degree remove.1 w
    change (H.neighborSet w).ncard + _ = _ at sum
    rw [cubic w] at sum
    omega
  let v : Fin n := Classical.choice connected.nonempty
  let c := H.connectedComponentMk v
  have hv : v ∈ c.supp := by simp [c]
  have cycles : H.IsCycles := fun {_} _ => hdegree _
  have neighbor : (H.neighborSet v).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [hdegree]; decide)
  obtain ⟨p,hp,hverts⟩ := cycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hv neighbor
  have allVerts (w : Fin n) : w ∈ p.toSubgraph.verts := by
    rw [hverts, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact connected _ _
  have fpath : f ∈ p.edges := by
    induction f using Sym2.inductionOn with
    | hf x y =>
      apply p.mem_edges_toSubgraph.mp
      exact p.toSubgraph.mem_edgeSet.mpr
        ((hp.adj_toSubgraph_iff_of_isCycles cycles (allVerts x) y).mpr (H.mem_edgeSet.mp hfH))
  refine ⟨v,p.mapLe subgraph,?_,by simpa only [Walk.edges_mapLe_eq_edges] using fpath⟩
  apply Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr
  exact ⟨hp.mapLe subgraph, fun w => by
    simpa only [Walk.support_mapLe_eq_support] using p.mem_verts_toSubgraph.mp (allVerts w)⟩

private theorem nonHamiltonMatching_lt {n : ℕ} {G : SimpleGraph (Fin n)}
    (cubic : graphCubic G) {f : Sym2 (Fin n)} (fedge : f ∈ G.edgeSet)
    (noCycle : ¬ edgeHasHamiltonCycle G f) {M : Finset (Sym2 (Fin n))}
    (remove : graphRemovable G 1 M) (keep : f ∉ M) :
    M.card < n / 2 := by
  have upper := cardMatching_le remove.1
  exact lt_of_le_of_ne upper (fun exactSize =>
    noCycle (perfectRemovable_hasCycle cubic fedge remove keep exactSize))

private theorem countSeparatedLeaves {n : ℕ} (H T : SimpleGraph (Fin n))
    (subgraph : T ≤ H) (minimumDegree : ∀ v, 2 ≤ (H.neighborSet v).ncard)
    (separated : ∀ x y, (T.neighborSet x).ncard = 1 →
      (T.neighborSet y).ncard = 1 → ¬ H.Adj x y) :
    graphLeafCount T ≤ (H.edgeSet \ T.edgeSet).ncard := by
  classical
  let leaves := (univ : Finset (Fin n)).filter (fun v => (T.neighborSet v).ncard = 1)
  have available (v : ↥leaves) : ∃ e ∈ (H.edgeSet \ T.edgeSet).toFinset, v.val ∈ e := by
    have lv : (T.neighborSet v.val).ncard = 1 := (mem_filter.mp v.property).2
    have smaller : T.neighborSet v.val ⊂ H.neighborSet v.val := by
      refine lt_iff_le_not_ge.mpr ⟨neighborSet_mono subgraph v.val, ?_⟩
      intro reverse
      have upper := Set.ncard_le_ncard reverse
      have lower := minimumDegree v.val
      omega
    obtain ⟨w, hw, hnw⟩ := Set.exists_of_ssubset smaller
    refine ⟨s(v.val,w), Set.mem_toFinset.mpr ⟨H.mem_edgeSet.mpr hw, ?_⟩, by simp⟩
    exact fun he => hnw (T.mem_edgeSet.mp he)
  choose edge inOutside incident using available
  have inj : Function.Injective edge := by
    intro x y same
    apply Subtype.ext
    by_contra different
    have ex := incident x
    have ey := incident y
    rw [← same] at ey
    have both {e : Sym2 (Fin n)} (hex : x.val ∈ e) (hey : y.val ∈ e) :
        e = s(x.val,y.val) := by
      induction e using Sym2.inductionOn with
      | hf a b =>
        rcases Sym2.mem_iff.mp hex with eqx | eqx <;>
          rcases Sym2.mem_iff.mp hey with eqy | eqy <;>
          simp_all
    have verts : edge x = s(x.val,y.val) := both ex ey
    have h := (Set.mem_toFinset.mp (inOutside x)).1
    rw [verts] at h
    exact separated _ _ (mem_filter.mp x.property).2 (mem_filter.mp y.property).2
      (H.mem_edgeSet.mp h)
  rw [Set.ncard_eq_toFinset_card']
  change leaves.card ≤ _
  rw [← card_attach]
  exact card_le_card_of_injOn edge (fun v _ => inOutside v)
    (fun x _ y _ same => inj same)

private theorem leafUpperFromSeparatedTree {n : ℕ} {G : SimpleGraph (Fin n)}
    (cubic : graphCubic G) {f : Sym2 (Fin n)} {l : ℕ}
    (least : IsLeast
      {x | ∃ T : SimpleGraph (Fin n), T ≤ G ∧ T.IsTree ∧ f ∈ T.edgeSet ∧ x = graphLeafCount T}
      l)
    {M : Finset (Sym2 (Fin n))} (removable : graphRemovable G 1 M)
    (T : SimpleGraph (Fin n)) (tree : T.IsTree) (through : f ∈ T.edgeSet)
    (subgraph : T ≤ G.deleteEdges (M : Set _))
    (separated : ∀ x y, (T.neighborSet x).ncard = 1 →
      (T.neighborSet y).ncard = 1 → ¬ (G.deleteEdges (M : Set _)).Adj x y) :
    M.card ≤ n / 2 + 1 - l := by
  classical
  let H := G.deleteEdges (M : Set _)
  have HG : H ≤ G := deleteEdges_le _
  have leLeaf : l ≤ graphLeafCount T := least.2 ⟨T,subgraph.trans HG,tree,through,rfl⟩
  have minDegree (v : Fin n) : 2 ≤ (H.neighborSet v).ncard := by
    have h := deleteMatching_degree removable.1 v
    change (H.neighborSet v).ncard + _ = _ at h
    rw [cubic v] at h
    have bound := boundedIncidences removable.1 v
    omega
  have count := countSeparatedLeaves H T subgraph minDegree separated
  rw [Set.ncard_eq_toFinset_card'] at count
  have htree : T.edgeSet.toFinset.card + 1 = n := by
    simpa [edgeFinset] using tree.card_edgeFinset
  have hG : 2 * G.edgeSet.toFinset.card = 3 * n := by
    have dg (v : Fin n) : G.degree v = 3 := by simpa using cubic v
    simpa [edgeFinset,dg,mul_comm] using G.sum_degrees_eq_twice_card_edges.symm
  have gsplit : H.edgeSet.toFinset.card + M.card = G.edgeSet.toFinset.card := by
    have Msub : M ⊆ G.edgeSet.toFinset := fun e he => Set.mem_toFinset.mpr (removable.1.1 he)
    have h := card_sdiff_add_card_eq_card Msub
    simpa [H, edgeSet_deleteEdges, Set.toFinset_sdiff] using h
  have hsplit :
      ((H.edgeSet \ T.edgeSet).toFinset).card + T.edgeSet.toFinset.card = H.edgeSet.toFinset.card := by
    have incl : T.edgeSet.toFinset ⊆ H.edgeSet.toFinset :=
      fun _ he => Set.mem_toFinset.mpr (edgeSet_mono subgraph (Set.mem_toFinset.mp he))
    simpa [Set.toFinset_sdiff] using card_sdiff_add_card_eq_card incl
  have size := cubic_even cubic
  omega

private theorem walkLeavesSet {V : Type*} {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) (S : Set V) (inside : x ∈ S) (outside : y ∉ S) :
    ∃ a ∈ S, ∃ b ∉ S, G.Adj a b := by
  classical
  induction p with
  | nil => exact (outside inside).elim
  | @cons a b c hab rest ih =>
    by_cases hb : b ∈ S
    · exact ih hb outside
    · exact ⟨a,inside,b,hb,hab⟩

private theorem twoIncidentPathEdges {n : ℕ} {T : SimpleGraph (Fin n)}
    (connected : T.Connected) {x y z : Fin n} (xy : x ≠ y) (zx : z ≠ x) (zy : z ≠ y)
    (hx : (T.neighborSet x).ncard = 1) (hy : (T.neighborSet y).ncard = 1)
    (hz : (T.neighborSet z).ncard = 1) (p : T.Walk x y) (hp : p.IsPath) :
    ∃ v a b c : Fin n, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      s(v,a) ∈ p.edges ∧ s(v,b) ∈ p.edges ∧ T.Adj v c := by
  classical
  let S : Set (Fin n) := {v | v ∈ p.support}
  have hzOut : z ∉ S := by
    intro inSupport
    obtain ⟨i,hi,hiLen⟩ := Walk.mem_support_iff_exists_getVert.mp inSupport
    have hpos : i ≠ 0 := by rintro rfl; exact zx (by simpa using hi.symm)
    have hlt : i < p.length := by
      by_contra! test
      exact zy (hi.symm.trans (p.getVert_of_length_le test))
    have pair := hp.ncard_neighborSet_toSubgraph_internal_eq_two hpos hlt
    rw [hi] at pair
    have sub : p.toSubgraph.neighborSet z ⊆ T.neighborSet z :=
      fun w hw => p.toSubgraph.adj_sub hw
    have bound := Set.ncard_le_ncard sub
    omega
  obtain ⟨q⟩ := connected x z
  obtain ⟨v,hv,c,hc,hvc⟩ := walkLeavesSet q S (by exact p.start_mem_support) hzOut
  have pn : ¬ p.Nil := Walk.not_nil_of_ne xy
  have endpoint {u b : Fin n} (hu : (T.neighborSet u).ncard = 1)
      (hadj : p.toSubgraph.Adj u b) (huv : v = u) : False := by
    obtain ⟨w,hw⟩ := Set.ncard_eq_one.mp hu
    have member₁ : b ∈ T.neighborSet u := p.toSubgraph.adj_sub hadj
    have member₂ : c ∈ T.neighborSet u := huv ▸ hvc
    rw [hw,Set.mem_singleton_iff] at member₁ member₂
    exact hc (member₂.trans member₁.symm ▸
      p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hadj.symm))
  have vx : v ≠ x := fun h => endpoint hx (p.toSubgraph_adj_snd pn) h
  have vy : v ≠ y := fun h => endpoint hy (p.toSubgraph_adj_penultimate pn).symm h
  obtain ⟨i,hi,hiLen⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  have hpos : i ≠ 0 := by rintro rfl; exact vx (by simpa using hi.symm)
  have hlt : i < p.length := by
    by_contra! test
    exact vy (hi.symm.trans (p.getVert_of_length_le test))
  let a := p.getVert (i-1)
  let b := p.getVert (i+1)
  have aMem : a ∈ S := p.getVert_mem_support _
  have bMem : b ∈ S := p.getVert_mem_support _
  have adjA : p.toSubgraph.Adj a v := by
    have known := p.toSubgraph_adj_getVert (show i - 1 < p.length by omega)
    rwa [show i - 1 + 1 = i by omega,hi] at known
  have adjB : p.toSubgraph.Adj v b := by
    simpa only [hi] using p.toSubgraph_adj_getVert hlt
  have diff : a ≠ b := by
    intro eq
    have indexEq := hp.getVert_injOn (show i - 1 ∈ {j | j ≤ p.length} by simp; omega)
      (show i + 1 ∈ {j | j ≤ p.length} by simp; omega) eq
    omega
  exact ⟨v,a,b,c,diff,fun eq => hc (eq ▸ aMem),fun eq => hc (eq ▸ bMem),
    p.mem_edges_toSubgraph.mp (p.toSubgraph.mem_edgeSet.mpr adjA.symm),
    p.mem_edges_toSubgraph.mp (p.toSubgraph.mem_edgeSet.mpr adjB),hvc⟩


private theorem exchangeTree {n : ℕ} {H T : SimpleGraph (Fin n)}
    (tree : T.IsTree) (subgraph : T ≤ H) {x y : Fin n} (xy : H.Adj x y)
    (fresh : ¬ T.Adj x y) (p : T.Walk x y) (path : p.IsPath)
    {e : Sym2 (Fin n)} (ePath : e ∈ p.edges) :
    let K := T ⊔ SimpleGraph.edge x y
    let U := K.deleteEdges {e}
    U.IsTree ∧ U ≤ H ∧
      U.edgeSet = insert s(x,y) T.edgeSet \ {e} := by
  classical
  dsimp
  let K := T ⊔ SimpleGraph.edge x y
  let U := K.deleteEdges {e}
  have Tle : T ≤ K := le_sup_left
  have Kle : K ≤ H := sup_le subgraph ((edge_le_iff (G := H)).2 (.inr xy))
  have newLe : SimpleGraph.edge x y ≤ K := le_sup_right
  have newEdge : K.Adj x y :=
    newLe ((edge_adj x y x y).2 ⟨Or.inl ⟨rfl,rfl⟩,xy.ne⟩)
  let cycle : K.Walk y y := (p.mapLe Tle).cons newEdge.symm
  have xc : s(x,y) ∉ p.edges := fun h => fresh (p.adj_of_mem_edges h)
  have cyclic : cycle.IsCycle := by
    apply (Walk.cons_isCycle_iff _ _).2
    exact ⟨path.mapLe Tle, by simpa [Walk.edges_mapLe_eq_edges, Sym2.eq_swap] using xc⟩
  have onCycle : e ∈ cycle.edges := by
    change e ∈ s(y,x) :: (p.mapLe Tle).edges
    exact List.mem_cons_of_mem _ (by simpa only [Walk.edges_mapLe_eq_edges] using ePath)
  have connected : U.Connected :=
    (tree.connected.mono Tle).preconnected.connected_deleteEdges_of_not_isBridge
      (fun bridge => bridge.notMem_edges_of_isCycle cyclic onCycle)
  have eSet : e ∈ T.edgeSet := p.edges_subset_edgeSet ePath
  have notIn : s(x,y) ∉ T.edgeSet := fun h => fresh (T.mem_edgeSet.mp h)
  have addedSet : K.edgeSet = insert s(x,y) T.edgeSet := by
    simp [K, edgeSet_sup, edgeSet_edge_of_ne xy.ne, Set.union_comm]
  have finalSet : U.edgeSet = insert s(x,y) T.edgeSet \ {e} := by
    change (K.deleteEdges {e}).edgeSet = _
    rw [edgeSet_deleteEdges,addedSet]
  have finsetFinal : U.edgeFinset = (insert s(x,y) T.edgeFinset).erase e := by
    ext a
    simp [finalSet,and_comm]
  have count : U.edgeFinset.card = T.edgeFinset.card := by
    rw [finsetFinal, card_erase_of_mem, card_insert_of_notMem]
    · simp
    · exact fun h => notIn (mem_edgeFinset.mp h)
    · exact mem_insert_of_mem (mem_edgeFinset.mpr eSet)
  refine ⟨(isTree_iff_connected_and_card).mpr ⟨connected,?_⟩,
    (deleteEdges_le _).trans Kle, finalSet⟩
  change Nat.card U.edgeSet + 1 = Nat.card (Fin n)
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, count]
  simpa using tree.card_edgeFinset

private theorem singletonMatching {n : ℕ} {G : SimpleGraph (Fin n)}
    {e : Sym2 (Fin n)} (present : e ∈ G.edgeSet) : graphMatching G {e} := by
  simp [graphMatching, present]

private theorem leafExchangeDecreases {n : ℕ} {T : SimpleGraph (Fin n)}
    {x y v w : Fin n} (xy : x ≠ y) (fresh : ¬ T.Adj x y)
    (hx : (T.neighborSet x).ncard = 1) (hy : (T.neighborSet y).ncard = 1)
    (vdegree : 3 ≤ (T.neighborSet v).ncard) (vw : T.Adj v w) :
    graphLeafCount ((T ⊔ SimpleGraph.edge x y).deleteEdges {s(v,w)}) < graphLeafCount T := by
  classical
  let K := T ⊔ SimpleGraph.edge x y
  let U := K.deleteEdges {s(v,w)}
  have added : K.edgeSet = insert s(x,y) T.edgeSet := by
    simp [K, edgeSet_sup, edgeSet_edge_of_ne xy, Set.union_comm]
  have newEdge : s(x,y) ∈ K.edgeSet := by rw [added]; exact Set.mem_insert _ _
  have deleted : K.deleteEdges {s(x,y)} = T := by
    apply edgeSet_injective
    rw [edgeSet_deleteEdges,added]
    ext e
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
    have notOld : s(x,y) ∉ T.edgeSet := fun h => fresh (T.mem_edgeSet.mp h)
    by_cases h : e = s(x,y) <;> simp_all
  have oldEdge : s(v,w) ∈ K.edgeSet := edgeSet_mono (le_sup_left : T ≤ K) (T.mem_edgeSet.mpr vw)
  have increase (u : Fin n) :
      (T.neighborSet u).ncard + (if u = x ∨ u = y then 1 else 0) =
        (K.neighborSet u).ncard := by
    have count := deleteMatching_degree (singletonMatching newEdge) u
    rw [Finset.coe_singleton, deleted] at count
    by_cases h : u = x ∨ u = y <;> simpa [Finset.filter_singleton,Sym2.mem_iff,h] using count
  have decrease (u : Fin n) :
      (U.neighborSet u).ncard + (if u = v ∨ u = w then 1 else 0) =
        (K.neighborSet u).ncard := by
    have count := deleteMatching_degree (singletonMatching oldEdge) u
    by_cases h : u = v ∨ u = w <;> simpa [U,Finset.filter_singleton,Sym2.mem_iff,h] using count
  let leafSet (A : SimpleGraph (Fin n)) :=
    (univ : Finset (Fin n)).filter (fun a => (A.neighborSet a).ncard = 1)
  have incl : leafSet U ⊆ insert w (((leafSet T).erase x).erase y) := by
    intro u hu
    have hd : (U.neighborSet u).ncard = 1 := (mem_filter.mp hu).2
    by_cases uw : u = w
    · exact mem_insert.mpr (Or.inl uw)
    · apply mem_insert.mpr
      right
      have uv : u ≠ v := by
        intro eq
        have A := increase v
        have B := decrease v
        rw [eq] at hd
        rw [ite_eq_left (Or.inl rfl : v = v ∨ v = w)] at B
        split at A <;> omega
      have A := increase u
      have B := decrease u
      rw [ite_eq_right (not_or_intro uv uw),add_zero] at B
      have notxy : ¬(u = x ∨ u = y) := by
        intro disj
        rw [ite_eq_left disj, ← B, hd] at A
        rcases disj with rfl | rfl <;> omega
      rw [ite_eq_right notxy, ← B, hd, add_zero] at A
      apply mem_erase.mpr
      refine ⟨fun hy => notxy (Or.inr hy), mem_erase.mpr ⟨fun hx => notxy (Or.inl hx), ?_⟩⟩
      exact mem_filter.mpr ⟨mem_univ _, A⟩
  have hxMem : x ∈ leafSet T := mem_filter.mpr ⟨mem_univ _,hx⟩
  have hyMem : y ∈ (leafSet T).erase x :=
    mem_erase.mpr ⟨xy.symm,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
  have a := card_erase_add_one hxMem
  have b := card_erase_add_one hyMem
  have c := card_insert_le w (((leafSet T).erase x).erase y)
  have d := card_le_card incl
  change (leafSet U).card < (leafSet T).card
  omega

private theorem improveIfAdjacentLeaves {n : ℕ} {H T : SimpleGraph (Fin n)} {f : Sym2 (Fin n)}
    (tree : T.IsTree) (subgraph : T ≤ H) (through : f ∈ T.edgeSet)
    {x y z : Fin n} (xy : H.Adj x y) (zx : z ≠ x) (zy : z ≠ y)
    (hx : (T.neighborSet x).ncard = 1) (hy : (T.neighborSet y).ncard = 1)
    (hz : (T.neighborSet z).ncard = 1) :
    ∃ U : SimpleGraph (Fin n), U ≤ H ∧ U.IsTree ∧ f ∈ U.edgeSet ∧
      graphLeafCount U < graphLeafCount T := by
  classical
  obtain ⟨p,hp⟩ := tree.connected.exists_isPath x y
  obtain ⟨v,a,b,c,hab,hac,hbc,va,vb,vc⟩ :=
    twoIncidentPathEdges tree.connected xy.ne zx zy hx hy hz p hp
  have vdegree : 3 ≤ (T.neighborSet v).ncard :=
    (Set.two_lt_ncard (Set.toFinite _)).mpr
      ⟨a, p.adj_of_mem_edges va, b, p.adj_of_mem_edges vb, c, vc, hab, hac, hbc⟩
  have fresh : ¬T.Adj x y := by
    intro old
    have same (u : Fin n) (edgeU : T.Adj u x) : u = y := by
      obtain ⟨w,hw⟩ := Set.ncard_eq_one.mp hx
      have a : u ∈ T.neighborSet x := edgeU.symm
      have b : y ∈ T.neighborSet x := old
      rw [hw,Set.mem_singleton_iff] at a b
      exact a.trans b.symm
    have same' (u : Fin n) (edgeU : T.Adj u y) : u = x := by
      obtain ⟨w,hw⟩ := Set.ncard_eq_one.mp hy
      have a : u ∈ T.neighborSet y := edgeU.symm
      have b : x ∈ T.neighborSet y := old.symm
      rw [hw,Set.mem_singleton_iff] at a b
      exact a.trans b.symm
    obtain ⟨q⟩ := tree.connected x z
    obtain ⟨s,hs,t,ht,hst⟩ :=
      walkLeavesSet q {u | u = x ∨ u = y} (Or.inl rfl)
        (by exact fun h => h.elim zx zy)
    rcases hs with h | h
    · exact ht (Or.inr (same t (h ▸ hst.symm)))
    · exact ht (Or.inl (same' t (h ▸ hst.symm)))
  have different : s(v,a) ≠ s(v,b) := by
    intro equality
    rcases Sym2.eq_iff.mp equality with h | h
    · exact hab h.2
    · exact hab (h.2.trans h.1)
  have useEdge (w : Fin n) (he : s(v,w) ∈ p.edges) (notF : s(v,w) ≠ f) :
      ∃ U : SimpleGraph (Fin n), U ≤ H ∧ U.IsTree ∧ f ∈ U.edgeSet ∧
        graphLeafCount U < graphLeafCount T := by
    let U := (T ⊔ SimpleGraph.edge x y).deleteEdges {s(v,w)}
    obtain ⟨utree,ule,us⟩ := exchangeTree tree subgraph xy fresh p hp he
    have keep : f ∈ U.edgeSet := by
      rw [show U.edgeSet = _ from us]
      exact ⟨Set.mem_insert_of_mem _ through,notF.symm⟩
    exact ⟨U,ule,utree,keep,leafExchangeDecreases xy.ne fresh hx hy vdegree (p.adj_of_mem_edges he)⟩
  by_cases haf : s(v,a) = f
  · exact useEdge b vb (fun hbf => different (haf.trans hbf.symm))
  · exact useEdge a va haf

private theorem nonHamiltonMaximum {n : ℕ} {G : SimpleGraph (Fin n)}
    (cubic : graphCubic G) {f : Sym2 (Fin n)} (fedge : f ∈ G.edgeSet)
    (noCycle : ¬ edgeHasHamiltonCycle G f) {l : ℕ}
    (least : IsLeast
      {x | ∃ T : SimpleGraph (Fin n), T ≤ G ∧ T.IsTree ∧ f ∈ T.edgeSet ∧ x = graphLeafCount T} l) :
    removableMaximum G 1 f (n / 2 + 1 - l) := by
  classical
  obtain ⟨M,removable,keep,count⟩ := leafLower cubic least
  refine ⟨⟨M,removable,keep,count.symm⟩,?_⟩
  rintro _ ⟨Q,legal,avoids,rfl⟩
  let H := G.deleteEdges (Q : Set _)
  have connected : H.Connected := ((oneConnected_iff _).mp legal.2).2
  have subgraph : H ≤ G := deleteEdges_le _
  have fH : f ∈ H.edgeSet := by
    change f ∈ (G.deleteEdges (Q : Set _)).edgeSet
    rw [edgeSet_deleteEdges]
    exact ⟨fedge,avoids⟩
  obtain ⟨h,hl⟩ := leastLeafCount connected fH
  obtain ⟨T,TH,tree,fT,eq⟩ := hl.1
  subst h
  have leLeaf : l ≤ graphLeafCount T := least.2 ⟨T,TH.trans subgraph,tree,fT,rfl⟩
  by_cases few : graphLeafCount T ≤ 2
  · have lt := nonHamiltonMatching_lt cubic fedge noCycle legal avoids
    omega
  · have separate (x y : Fin n) (hx : (T.neighborSet x).ncard = 1)
        (hy : (T.neighborSet y).ncard = 1) : ¬ H.Adj x y := by
      intro adjacent
      let S := (univ : Finset (Fin n)).filter (fun v => (T.neighborSet v).ncard = 1)
      have countS : 2 < S.card := Nat.lt_of_not_ge few
      have xS : x ∈ S := mem_filter.mpr ⟨mem_univ _,hx⟩
      have yS : y ∈ S.erase x :=
        mem_erase.mpr ⟨adjacent.ne.symm,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
      have positive : 0 < ((S.erase x).erase y).card := by
        have a := card_erase_add_one xS
        have b := card_erase_add_one yS
        omega
      obtain ⟨z,zMem⟩ := card_pos.mp positive
      obtain ⟨zy,zMem⟩ := mem_erase.mp zMem
      obtain ⟨zx,zMem⟩ := mem_erase.mp zMem
      have hz : (T.neighborSet z).ncard = 1 := (mem_filter.mp zMem).2
      obtain ⟨U,UH,Utree,Uf,improved⟩ :=
        improveIfAdjacentLeaves tree TH fT adjacent zx zy hx hy hz
      exact (not_lt_of_ge (hl.2 ⟨U,UH,Utree,Uf,rfl⟩)) improved
    exact leafUpperFromSeparatedTree cubic least legal T tree fT TH separate


theorem wishpool_solution : wishpool_target_prop := by
  intro n G cubic connected f fedge
  obtain ⟨l,least⟩ := leastLeafCount connected fedge
  exact ⟨l,least,hamiltonMaximum cubic,
    fun h => nonHamiltonMaximum cubic fedge h least⟩
