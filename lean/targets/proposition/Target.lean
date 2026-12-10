import Mathlib

/-- The middle vertex lies on a shortest path between the other two vertices. -/
def RatherCoronaGP.OnGeodesic {V : Type} (G : SimpleGraph V) (u v w : V) : Prop :=
  G.Reachable u v ∧ G.Reachable v w ∧ G.dist u v + G.dist v w = G.dist u w

/-- No three distinct selected vertices lie on a common shortest path with one in the middle. -/
def RatherCoronaGP.IsGeneralPosition {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, u ≠ v → v ≠ w → u ≠ w →
    ¬ RatherCoronaGP.OnGeodesic G u v w

open Classical in
/-- The coefficient counting general position subsets of cardinality k. -/
noncomputable def RatherCoronaGP.alpha {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Finset V)).filter fun S =>
    S.card = k ∧ RatherCoronaGP.IsGeneralPosition G S).card

/-- Log-concavity of the coefficient sequence, extended by zero beyond its degree. -/
def RatherCoronaGP.IsLogConcave {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Prop :=
  ∀ k : ℕ, RatherCoronaGP.alpha G k * RatherCoronaGP.alpha G (k + 2) ≤
    RatherCoronaGP.alpha G (k + 1) ^ 2

/-- The left copy contains the original vertices and the right copy contains their leaves. -/
def RatherCoronaGP.corona {V : Type} (G : SimpleGraph V) : SimpleGraph (V ⊕ V) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr v => u = v
    | .inr u, .inl v => v = u
    | .inr _, .inr _ => False
  symm := by
    constructor
    intro x y h
    cases x with
    | inl u =>
      cases y with
      | inl v => exact G.adj_symm h
      | inr v => exact h
    | inr u =>
      cases y with
      | inl v => exact h
      | inr v => exact h
  loopless := by
    constructor
    intro x h
    cases x with
    | inl u => exact G.irrefl h
    | inr u => exact h

/-- The preservation question in Rather, arXiv:2603.06930v3, Section 7, page 28. -/
def wishpool_target_prop : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    RatherCoronaGP.IsLogConcave G → RatherCoronaGP.IsLogConcave (RatherCoronaGP.corona G)
