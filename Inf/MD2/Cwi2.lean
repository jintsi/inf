import Mathlib.Combinatorics.SimpleGraph.Trails
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace MD2.Cwi2

theorem Zad1 [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsRegularOfDegree d) (hV : Even (Fintype.card V)) (hE : Odd G.edgeFinset.card) :
    ¬G.IsEulerian := by
  have ⟨v⟩ := (Sym2.exists.mp (Finset.card_pos.mp hE.pos)).nonempty
  apply mt fun h => h.even_degree v
  have := G.sum_degrees_eq_twice_card_edges.symm
  have ⟨n, hn⟩ := hV.exists_two_nsmul
  simp_all [hG.degree_eq, mul_assoc, Nat.odd_mul]
