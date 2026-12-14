import Mathlib

open SimpleGraph

def graphCubic {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ v : Fin n, (G.neighborSet v).ncard = 3

noncomputable def graphLeafCount {n : ℕ} (T : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact (Finset.univ.filter (fun v => (T.neighborSet v).ncard = 1)).card

def edgeHasHamiltonCycle {n : ℕ} (G : SimpleGraph (Fin n)) (f : Sym2 (Fin n)) : Prop :=
  ∃ v, ∃ p : G.Walk v v, p.IsHamiltonianCycle ∧ f ∈ p.edges

def graphMatching {n : ℕ} (G : SimpleGraph (Fin n))
    (M : Finset (Sym2 (Fin n))) : Prop :=
  (M : Set (Sym2 (Fin n))) ⊆ G.edgeSet ∧
    ∀ e ∈ M, ∀ f ∈ M, ∀ v : Fin n, v ∈ e → v ∈ f → e = f

def graphKConnected {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  k < n ∧ ∀ S : Finset (Fin n), S.card < k →
    (G.induce ((S : Set (Fin n))ᶜ)).Connected

def graphRemovable {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    (M : Finset (Sym2 (Fin n))) : Prop :=
  graphMatching G M ∧ graphKConnected (G.deleteEdges (M : Set (Sym2 (Fin n)))) k

def removableMaximum {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    (f : Sym2 (Fin n)) (bound : ℕ) : Prop :=
  IsGreatest {m | ∃ M : Finset (Sym2 (Fin n)), graphRemovable G k M ∧ f ∉ M ∧ m = M.card}
    bound

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), graphCubic G → G.Connected →
    ∀ f ∈ G.edgeSet,
      ∃ l, IsLeast
        {x | ∃ T : SimpleGraph (Fin n), T ≤ G ∧ T.IsTree ∧ f ∈ T.edgeSet ∧ x = graphLeafCount T}
        l ∧
        (edgeHasHamiltonCycle G f → removableMaximum G 1 f (n / 2)) ∧
        (¬ edgeHasHamiltonCycle G f → removableMaximum G 1 f (n / 2 + 1 - l))
