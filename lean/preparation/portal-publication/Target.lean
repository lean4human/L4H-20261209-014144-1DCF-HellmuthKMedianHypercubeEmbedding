import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.InformationTheory.Hamming

/-- The vertex `z` belongs to the three pairwise shortest-path intervals. -/
def hellmuthInTripleInterval {V : Type} (G : SimpleGraph V) (a b c z : V) : Prop :=
  G.dist a z + G.dist z b = G.dist a b ∧
  G.dist a z + G.dist z c = G.dist a c ∧
  G.dist b z + G.dist z c = G.dist b c

/-- A medico vertex has a unique median with every pair of vertices. -/
def hellmuthMedico {V : Type} (G : SimpleGraph V) (μ : V) : Prop :=
  ∀ x y : V, ∃! z : V, hellmuthInTripleInterval G μ x y z

/-- Hellmuth and Thekkumpadan Puthiyaveedu, Problem 2, isometric form. -/
def wishpool_target_prop : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (k : ℕ),
    Finite V → G.Connected → 0 < k →
    (∃ medicos : Fin k ↪ V, ∀ i, hellmuthMedico G (medicos i)) →
    (¬ Nonempty (completeBipartiteGraph (Fin 2) (Fin 3) ↪g G)) →
    ∃ (n : ℕ) (f : V ↪ (Fin n → Bool)),
      ∀ x y : V, G.dist x y = hammingDist (f x) (f y)
