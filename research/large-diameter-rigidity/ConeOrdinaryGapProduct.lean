import ConeSmallDiameter

open scoped BigOperators
open Finset

namespace Cone

/-- The mean-zero difference product identity used in the first case of
Einollahzadeh and Karkhaneei's ordinary Laplacian sum proof. -/
theorem difference_product_identity {V : Type*} [Fintype V] (x y : V → ℝ)
    (mean_x : (∑ i, x i) = 0) (mean_y : (∑ i, y i) = 0) :
    (∑ i, ∑ j, (x i-x j)^2*(y i-y j)^2)/2 =
      (Fintype.card V : ℝ)*(∑ i, x i^2*y i^2) +
      (∑ i, x i^2)*(∑ i, y i^2) + 2*(∑ i, x i*y i)^2 := by
  let A := ∑ i, x i^2*y i^2
  have expand (i j : V) : (x i-x j)^2*(y i-y j)^2 =
      (x i^2*y i^2 + x j^2*y j^2) +
      (x i^2*y j^2 + y i^2*x j^2) +
      4*(x i*y i)*(x j*y j) -
      (2*(x i^2*y i)*y j + 2*(x i*y i^2)*x j +
        2*x i*(x j*y j^2) + 2*y i*(x j^2*y j)) := by ring
  have first : (∑ i : V, ∑ j : V, (x i^2*y i^2 + x j^2*y j^2)) =
      2*(Fintype.card V : ℝ)*A := by
    simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,A]
    ring
  have second : (∑ i : V, ∑ j : V, (x i^2*y j^2 + y i^2*x j^2)) =
      2*(∑ i, x i^2)*(∑ i, y i^2) := by
    simp only [sum_add_distrib,← mul_sum,← sum_mul]
    ring
  have cross : (∑ i : V, ∑ j : V, 4*(x i*y i)*(x j*y j)) = 4*(∑ i, x i*y i)^2 := by
    simp only [← mul_sum,← sum_mul]
    ring
  have last : (∑ i : V, ∑ j : V, (2*(x i^2*y i)*y j + 2*(x i*y i^2)*x j +
        2*x i*(x j*y j^2) + 2*y i*(x j^2*y j))) = 0 := by
    simp only [sum_add_distrib,← mul_sum,mean_y,mean_x,mul_zero,zero_add,← sum_mul]
    simp only [zero_mul,add_zero]
  calc
    _ = ((∑ i : V, ∑ j : V, (x i^2*y i^2 + x j^2*y j^2)) +
        (∑ i : V, ∑ j : V, (x i^2*y j^2 + y i^2*x j^2)) +
        (∑ i : V, ∑ j : V, 4*(x i*y i)*(x j*y j)) -
        (∑ i : V, ∑ j : V, (2*(x i^2*y i)*y j + 2*(x i*y i^2)*x j +
          2*x i*(x j*y j^2) + 2*y i*(x j^2*y j))))/2 := by
      simp only [expand,sum_sub_distrib,sum_add_distrib]
    _ = _ := by rw [first,second,cross,last]; dsimp [A]; ring

theorem ordinary_gap_sum_of_unit_ranges {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) (x y : V → ℝ) (mean_x : (∑ i, x i) = 0) (mean_y : (∑ i, y i) = 0)
    (unit_x : (∑ i, x i^2) = 1) (unit_y : (∑ i, y i^2) = 1)
    (range_x : ∀ i j, (x i-x j)^2 ≤ 1) (range_y : ∀ i j, (y i-y j)^2 ≤ 1) :
    1 ≤ edgeEnergy G x + edgeEnergy Gᶜ y := by
  classical
  have id := difference_product_identity x y mean_x mean_y
  have lower : 1 ≤ (∑ i, ∑ j, (x i-x j)^2*(y i-y j)^2)/2 := by
    rw [id,unit_x,unit_y]
    have nonnegative : 0 ≤ (Fintype.card V : ℝ)*(∑ i, x i^2*y i^2) :=
      mul_nonneg (by positivity) (sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    nlinarith only [sq_nonneg (∑ i, x i*y i),nonnegative]
  let comp (i j : V) : ℝ := @ite ℝ (Gᶜ.Adj i j) (Classical.propDecidable _) ((y i-y j)^2) 0
  have point (i j : V) : (x i-x j)^2*(y i-y j)^2 ≤
      (if G.Adj i j then (x i-x j)^2 else 0)+comp i j := by
    dsimp [comp]
    by_cases same : i=j
    · subst j
      simp
    · by_cases edge : G.Adj i j
      · have no : ¬ Gᶜ.Adj i j := fun h => (SimpleGraph.compl_adj _ _ _).mp h |>.2 edge
        simpa [edge,no] using mul_le_mul_of_nonneg_left (range_y i j) (sq_nonneg (x i-x j))
      · have e : Gᶜ.Adj i j := (SimpleGraph.compl_adj _ _ _).mpr ⟨same,edge⟩
        simpa [edge,e] using mul_le_mul_of_nonneg_right (range_x i j) (sq_nonneg (y i-y j))
  have sums : (∑ i, ∑ j, (x i-x j)^2*(y i-y j)^2) ≤
      ∑ i, ∑ j, ((if G.Adj i j then (x i-x j)^2 else 0)+comp i j) :=
    sum_le_sum (fun i _ => sum_le_sum (fun j _ => point i j))
  have upper := div_le_div_of_nonneg_right sums (by norm_num : 0 ≤ (2 : ℝ))
  unfold edgeEnergy
  rw [← add_div]
  simp only [sum_add_distrib] at upper
  exact lower.trans upper

#print axioms difference_product_identity
#print axioms ordinary_gap_sum_of_unit_ranges

end Cone
