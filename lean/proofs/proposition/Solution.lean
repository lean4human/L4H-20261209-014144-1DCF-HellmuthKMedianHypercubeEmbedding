-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S3.Combinatorics.Graph.Distances.MedicoPartialCube

open D5.S3.Combinatorics.Graph.Distances.MedicoConvexSubgraph (Medico)
open D5.S3.Combinatorics.Graph.Distances.MedicoPartialCube
  (exists_isometric_hypercube_embedding_of_medico)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)

-- This distance argument follows the private lemmas in MedicoPartialCube.lean.
-- A walk of optimal length is obtained by updating each differing coordinate once.
private theorem cubeWalkOfHammingLength {n : ℕ} (x y : Fin n → Bool) :
    ∃ walk : (hypercube n).Walk x y, walk.length = hammingDist x y := by
  generalize hDistance : hammingDist x y = d
  induction d generalizing x with
  | zero =>
    have hxy := hammingDist_eq_zero.mp hDistance
    subst x
    exact ⟨.nil, rfl⟩
  | succ d ih =>
    have hxy := hammingDist_ne_zero.mp (hDistance.trans_ne (Nat.succ_ne_zero d))
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! h
      exact hxy (funext h)
    let z := Function.update x i (y i)
    have hStep : (hypercube n).Adj x z := by
      change hammingDist x z = 1
      unfold hammingDist
      have hDiff : Finset.univ.filter (fun j => x j ≠ z j) = {i} := by
        ext j
        by_cases hji : j = i <;> simp_all [z]
      rw [hDiff, Finset.card_singleton]
    let differences := Finset.univ.filter (fun j => x j ≠ y j)
    have hMem : i ∈ differences := by simp [differences, hi]
    have hRemaining : Finset.univ.filter (fun j => z j ≠ y j) = differences.erase i := by
      ext j
      by_cases hji : j = i <;> simp_all [z, differences]
    have hNext : hammingDist z y = d := by
      change differences.card = d + 1 at hDistance
      unfold hammingDist
      rw [hRemaining, Finset.card_erase_of_mem hMem, hDistance, Nat.add_sub_cancel]
    obtain ⟨walk, hWalk⟩ := ih z hNext
    exact ⟨.cons hStep walk, by simp [hWalk]⟩

private theorem cubeDistEqHammingDist {n : ℕ} (x y : Fin n → Bool) :
    (hypercube n).dist x y = hammingDist x y := by
  have lowerBound {u v : Fin n → Bool} (walk : (hypercube n).Walk u v) :
      hammingDist u v ≤ walk.length := by
    induction walk with
    | nil => simp
    | @cons a b c hAdj tail ih =>
      have hStep : hammingDist a b = 1 := hAdj
      calc
        hammingDist a c ≤ hammingDist a b + hammingDist b c := hammingDist_triangle a b c
        _ ≤ (.cons hAdj tail : (hypercube n).Walk a c).length := by
          rw [SimpleGraph.Walk.length_cons, hStep, Nat.add_comm 1]
          exact Nat.succ_le_succ ih
  obtain ⟨walk, hWalk⟩ := cubeWalkOfHammingLength x y
  have reachable : (hypercube n).Reachable x y := ⟨walk⟩
  obtain ⟨shortest, hShortest⟩ := reachable.exists_walk_length_eq_dist
  exact le_antisymm (hWalk ▸ SimpleGraph.dist_le walk) (hShortest ▸ lowerBound shortest)

theorem wishpool_solution : wishpool_target_prop := by
  intro V G k hFinite hConnected hk hMedicos hNoK23
  let : Finite V := hFinite
  obtain ⟨medicos, hMedico⟩ := hMedicos
  let i : Fin k := ⟨0, hk⟩
  have hRoot : Medico G (medicos i) := by
    intro x y _ _ _
    exact hMedico i x y
  obtain ⟨n, f, hDist⟩ :=
    exists_isometric_hypercube_embedding_of_medico hConnected hRoot hNoK23
  exact ⟨n, f, fun x y => (hDist x y).symm.trans (cubeDistEqHammingDist (f x) (f y))⟩
