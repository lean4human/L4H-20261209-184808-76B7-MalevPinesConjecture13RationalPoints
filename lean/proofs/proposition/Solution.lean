-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S0.Certificates.Algebra.MalevPinesRationalPointRefutation

open D5.S0.Certificates.Algebra

private def toTargetMonomial :
    MalevPinesRationalPointRefutation.Monomial → MalevPinesRationalPoints.Monomial
  | .var => .var
  | .mul left right => .mul (toTargetMonomial left) (toTargetMonomial right)

private theorem toTargetMonomial_degree (m : MalevPinesRationalPointRefutation.Monomial) :
    (toTargetMonomial m).degree = m.degree := by
  induction m with
  | var => rfl
  | mul left right leftIH rightIH =>
    change (toTargetMonomial left).degree + (toTargetMonomial right).degree =
      left.degree + right.degree
    rw [leftIH, rightIH]

private theorem toTargetMonomial_eval {F : Type} [Field F]
    (x : Fin 4 → F) (m : MalevPinesRationalPointRefutation.Monomial) :
    (toTargetMonomial m).evalMonomial x = m.evalMonomial x := by
  induction m with
  | var => rfl
  | mul left right leftIH rightIH =>
    change MalevPinesRationalPoints.product ((toTargetMonomial left).evalMonomial x)
        ((toTargetMonomial right).evalMonomial x) =
      MalevPinesRationalPoints.product (left.evalMonomial x) (right.evalMonomial x)
    rw [leftIH, rightIH]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply MalevPinesRationalPointRefutation.result
  intro F _ p d hp hc
  have hDegree : ∀ m ∈ p.support, (toTargetMonomial m).degree = d := by
    intro m hm
    rw [toTargetMonomial_degree]
    exact hp m hm
  have hSum : p.support.sum (fun m => p m) ≠ 0 := hc
  have hDense := h F p.support toTargetMonomial (fun m => p m) d hDegree hSum
  have hEval : MalevPinesRationalPoints.evaluate p.support toTargetMonomial (fun m => p m) =
      MalevPinesRationalPointRefutation.evaluate p := by
    funext x
    change p.support.sum (fun m => p m • (toTargetMonomial m).evalMonomial x) =
      p.support.sum (fun m => p m • m.evalMonomial x)
    simp only [toTargetMonomial_eval]
  rw [hEval] at hDense
  exact hDense
