import Mathlib.Combinatorics.SimpleGraph.Trails
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

namespace MD2.Cwi2

open SimpleGraph

theorem Zad1a : ¬(completeGraph (Fin 2)).IsEulerian ∧ ¬(completeGraph (Fin 2)).IsHamiltonian := by
  simp; apply mt fun h => h.even_degree; simp

@[simps]
def hourglass : SimpleGraph (Fin 5) where
  Adj v w := v ≠ w ∧ (v = 0 ∨ w = 0 ∨ v + w = 0)
  symm.symm := by rintro a b ⟨hn, rfl | rfl | h⟩ <;> simp_all [hn.symm, add_comm]

theorem Zad1b : hourglass.IsEulerian ∧ ¬hourglass.IsHamiltonian := by
  use! 0, Walk.nil.cons (show hourglass.Adj 1 0 by simp) |>.cons (u := 4) (by simp) |>.cons
    (u := 0) (by simp) |>.cons (u := 2) (by simp) |>.cons (u := 3) (by simp) |>.cons (by simp)
  · simp [Walk.IsEulerian, Sym2.forall, Fin.forall_fin_succ]
  apply mt fun h => (h.exists_isHamiltonianCycle 0).imp
    fun _ => Walk.isHamiltonianCycle_iff_isCycle_and_length_eq_natCard.mp
  intro ⟨p, hc, hp⟩; simp at hp; rcases p with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, p⟩⟩⟩ <;> simp at hp
  rename_i v1 v2 v3
  have : v2 = 0 ∨ v1 = v3 ∨ v3 = 0 := by simp at h1 h2 h3; grind
  apply Walk.IsCycle.support_nodup at hc; simp at hc
  rcases this with rfl | rfl | rfl
  · simp at hc
  · simp at hc
  have := Walk.isPath_iff_nil.mp (Walk.IsPath.mk' hc.right.right) |>.length_eq_zero; simp_all

theorem Zad1c : ¬(completeGraph (Fin 4)).IsEulerian ∧ (completeGraph (Fin 4)).IsHamiltonian := by
  simp; apply mt fun h => h.even_degree; simp [Odd]

theorem Zad1d : (cycleGraph 3).IsEulerian ∧ (cycleGraph 3).IsHamiltonian := by
  simp; use 0, cycleGraph.cycle _; simp [Walk.isEulerian_iff_isTrail_and_length_eq_encard_edgeSet]
  use cycleGraph.isCycle_cycle.isTrail
  rw [cycleGraph_three_eq_top, ← coe_edgeFinset, Set.encard_coe_eq_coe_finsetCard,
    card_edgeFinset_top_eq_card_choose_two]; simp
