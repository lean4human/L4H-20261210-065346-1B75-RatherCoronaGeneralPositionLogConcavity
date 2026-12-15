import Target

private abbrev RatherCheck.cycle : SimpleGraph (Fin 6) := SimpleGraph.cycleGraph 6

private def RatherCheck.cycleDist (u v : Fin 6) : ℕ :=
  min ((u.val + 6 - v.val) % 6) ((v.val + 6 - u.val) % 6)

private def RatherCheck.project : Fin 6 ⊕ Fin 6 → Fin 6 := Sum.elim id id

private def RatherCheck.leaf : Fin 6 ⊕ Fin 6 → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)

private def RatherCheck.coronaDist (u v : Fin 6 ⊕ Fin 6) : ℕ :=
  if u = v then 0 else
    RatherCheck.leaf u + RatherCheck.cycleDist (RatherCheck.project u) (RatherCheck.project v) +
      RatherCheck.leaf v

private theorem RatherCheck.walk_lower {V : Type} {G : SimpleGraph V}
    (d : V → V → ℕ) (hdiag : ∀ v, d v v = 0)
    (hedge : ∀ u v w, G.Adj v w → d u w ≤ d u v + 1)
    {u v : V} (p : G.Walk u v) : d u v ≤ p.length := by
  have acc : ∀ {x y : V} (r : G.Walk x y), d u y ≤ d u x + r.length := by
    intro x y r
    induction r with
    | nil => simp
    | cons ha r ih =>
      simp only [SimpleGraph.Walk.length_cons]
      have hh := hedge u _ _ ha
      omega
  simpa [hdiag] using acc p

private theorem RatherCheck.walk_upper {V : Type} {G : SimpleGraph V}
    (d : V → V → ℕ) (hdiag : ∀ v, d v v = 0)
    (hstep : ∀ u v, u ≠ v → ∃ w, G.Adj v w ∧ d u w + 1 = d u v)
    (u v : V) : ∃ p : G.Walk u v, p.length = d u v := by
  generalize hdist : d u v = k
  induction k using Nat.strong_induction_on generalizing v with
  | h k ih =>
    by_cases he : u = v
    · subst v
      exact ⟨.nil, by simpa [hdiag] using hdist⟩
    · obtain ⟨w, hvw, hw⟩ := hstep u v he
      obtain ⟨p, hp⟩ := ih (d u w) (by omega) w rfl
      exact ⟨p.concat (G.adj_symm hvw), by simp [hp]; omega⟩

private theorem RatherCheck.distance {V : Type} {G : SimpleGraph V}
    (d : V → V → ℕ) (hdiag : ∀ v, d v v = 0)
    (hedge : ∀ u v w, G.Adj v w → d u w ≤ d u v + 1)
    (hstep : ∀ u v, u ≠ v → ∃ w, G.Adj v w ∧ d u w + 1 = d u v) :
    (∀ u v, G.Reachable u v) ∧ ∀ u v, G.dist u v = d u v := by
  have hre : ∀ u v, G.Reachable u v := fun u v =>
    (RatherCheck.walk_upper d hdiag hstep u v).elim (fun p _ => ⟨p⟩)
  refine ⟨hre, fun u v => ?_⟩
  obtain ⟨p, hp⟩ := RatherCheck.walk_upper d hdiag hstep u v
  obtain ⟨q, hq⟩ := (hre u v).exists_walk_length_eq_dist
  exact le_antisymm (hp ▸ G.dist_le p) (hq ▸ RatherCheck.walk_lower d hdiag hedge q)

private theorem RatherCheck.cycle_metric :
    (∀ u v, RatherCheck.cycle.Reachable u v) ∧
      ∀ u v, RatherCheck.cycle.dist u v = RatherCheck.cycleDist u v := by
  apply RatherCheck.distance
  · decide +kernel
  · decide +kernel
  · decide +kernel

private instance RatherCheck.coronaAdjDecidable :
    DecidableRel (RatherCoronaGP.corona RatherCheck.cycle).Adj :=
  fun u v => match u, v with
  | .inl a, .inl b => inferInstanceAs (Decidable (RatherCheck.cycle.Adj a b))
  | .inl a, .inr b => inferInstanceAs (Decidable (a = b))
  | .inr a, .inl b => inferInstanceAs (Decidable (b = a))
  | .inr _, .inr _ => inferInstanceAs (Decidable False)

private theorem RatherCheck.corona_metric :
    (∀ u v, (RatherCoronaGP.corona RatherCheck.cycle).Reachable u v) ∧
    ∀ u v, (RatherCoronaGP.corona RatherCheck.cycle).dist u v = RatherCheck.coronaDist u v := by
  apply RatherCheck.distance
  · decide +kernel
  · decide +kernel
  · decide +kernel

private def RatherCheck.isPosition {V : Type} [DecidableEq V] (d : V → V → ℕ)
    (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, u ≠ v → v ≠ w → u ≠ w →
    d u v + d v w ≠ d u w

private instance RatherCheck.isPositionDecidable {V : Type} [DecidableEq V]
    (d : V → V → ℕ) (S : Finset V) : Decidable (RatherCheck.isPosition d S) := by
  unfold RatherCheck.isPosition
  infer_instance

private def RatherCheck.coefficient {V : Type} [Fintype V] [DecidableEq V]
    (d : V → V → ℕ) (k : ℕ) : ℕ :=
  (((Finset.univ : Finset V).powersetCard k).filter (RatherCheck.isPosition d)).card

private theorem RatherCheck.coefficient_eq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d : V → V → ℕ) (hre : ∀ u v, G.Reachable u v)
    (hd : ∀ u v, G.dist u v = d u v) (k : ℕ) :
    RatherCoronaGP.alpha G k = RatherCheck.coefficient d k := by
  unfold RatherCoronaGP.alpha RatherCheck.coefficient
  congr 1
  ext S
  have he : RatherCoronaGP.IsGeneralPosition G S ↔ RatherCheck.isPosition d S := by
    simp only [RatherCoronaGP.IsGeneralPosition, RatherCoronaGP.OnGeodesic, hre, hd, true_and,
      RatherCheck.isPosition, ne_eq]
  simp [he, Finset.mem_powersetCard]

private theorem RatherCheck.cycle_coefficient (k : Fin 7) :
    RatherCheck.coefficient RatherCheck.cycleDist k.val =
      ([1, 6, 15, 2, 0, 0, 0] : List ℕ)[k.val]! := by
  fin_cases k <;> decide +kernel

private theorem RatherCheck.cycle_log_concave : RatherCoronaGP.IsLogConcave RatherCheck.cycle := by
  intro k
  by_cases hk : k < 5
  · rw [RatherCheck.coefficient_eq _ RatherCheck.cycleDist
      RatherCheck.cycle_metric.1 RatherCheck.cycle_metric.2,
      RatherCheck.coefficient_eq _ RatherCheck.cycleDist
      RatherCheck.cycle_metric.1 RatherCheck.cycle_metric.2,
      RatherCheck.coefficient_eq _ RatherCheck.cycleDist
      RatherCheck.cycle_metric.1 RatherCheck.cycle_metric.2]
    have h0 := RatherCheck.cycle_coefficient ⟨k, by omega⟩
    have h1 := RatherCheck.cycle_coefficient ⟨k + 1, by omega⟩
    have h2 := RatherCheck.cycle_coefficient ⟨k + 2, by omega⟩
    have h : ([1, 6, 15, 2, 0, 0, 0] : List ℕ)[k]! *
        ([1, 6, 15, 2, 0, 0, 0] : List ℕ)[k + 2]! ≤
        ([1, 6, 15, 2, 0, 0, 0] : List ℕ)[k + 1]! ^ 2 := by
      interval_cases k <;> decide
    rw [h0, h1, h2]
    exact h
  · rw [RatherCheck.coefficient_eq _ RatherCheck.cycleDist
      RatherCheck.cycle_metric.1 RatherCheck.cycle_metric.2 (k + 2)]
    have he : (Finset.univ : Finset (Fin 6)).powersetCard (k + 2) = ∅ := by
      apply Finset.powersetCard_eq_empty.mpr
      simpa using (show 6 < k + 2 by omega)
    simp [RatherCheck.coefficient, he]

private theorem RatherCheck.corona_coefficient_four :
    RatherCheck.coefficient RatherCheck.coronaDist 4 = 39 := by decide +kernel

private theorem RatherCheck.corona_coefficient_five :
    RatherCheck.coefficient RatherCheck.coronaDist 5 = 6 := by decide +kernel

private theorem RatherCheck.corona_coefficient_six :
    RatherCheck.coefficient RatherCheck.coronaDist 6 = 1 := by decide +kernel

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have failure := h (Fin 6) RatherCheck.cycle RatherCheck.cycle_log_concave 4
  change RatherCoronaGP.alpha _ 4 * RatherCoronaGP.alpha _ 6 ≤
    RatherCoronaGP.alpha _ 5 ^ 2 at failure
  simp only [RatherCheck.coefficient_eq _ RatherCheck.coronaDist
    RatherCheck.corona_metric.1 RatherCheck.corona_metric.2,
    RatherCheck.corona_coefficient_four, RatherCheck.corona_coefficient_five,
    RatherCheck.corona_coefficient_six] at failure
  omega
