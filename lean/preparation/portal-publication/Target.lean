import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-- Coordinates in the ordered basis `(1, P, R, S)`. -/
abbrev MalevPinesRationalPoints.Points (F : Type*) := Fin 4 → F

/-- The bilinear multiplication with unit, idempotent basis, and `PR = P`,
`PS = S`, `RS = R`. -/
def MalevPinesRationalPoints.product {F : Type*} [CommRing F]
    (x y : MalevPinesRationalPoints.Points F) : MalevPinesRationalPoints.Points F :=
  ![x 0 * y 0,
    x 0 * y 1 + x 1 * y 0 + x 1 * y 1 + x 1 * y 2 + x 2 * y 1,
    x 0 * y 2 + x 2 * y 0 + x 2 * y 2 + x 2 * y 3 + x 3 * y 2,
    x 0 * y 3 + x 3 * y 0 + x 3 * y 3 + x 1 * y 3 + x 3 * y 1]

/-- Binary brackets record the multiplication order of a monomial in one variable. -/
inductive MalevPinesRationalPoints.Monomial where
  | var
  | mul (left right : MalevPinesRationalPoints.Monomial)

def MalevPinesRationalPoints.Monomial.degree :
    MalevPinesRationalPoints.Monomial → ℕ
  | .var => 1
  | .mul left right => left.degree + right.degree

def MalevPinesRationalPoints.Monomial.evalMonomial {F : Type*} [CommRing F]
    (x : MalevPinesRationalPoints.Points F) :
    MalevPinesRationalPoints.Monomial → MalevPinesRationalPoints.Points F
  | .var => x
  | .mul left right =>
    MalevPinesRationalPoints.product (left.evalMonomial x) (right.evalMonomial x)

/-- Evaluation of a polynomial presented as a finite family of terms. -/
def MalevPinesRationalPoints.evaluate {F : Type*} [CommRing F] {ι : Type}
    (s : Finset ι) (m : ι → MalevPinesRationalPoints.Monomial) (c : ι → F)
    (x : MalevPinesRationalPoints.Points F) : MalevPinesRationalPoints.Points F :=
  s.sum fun i => c i • (m i).evalMonomial x

noncomputable def MalevPinesRationalPoints.pointToPrime {F : Type*} [Field F]
    (x : MalevPinesRationalPoints.Points F) : PrimeSpectrum (MvPolynomial (Fin 4) F) :=
  ⟨RingHom.ker (MvPolynomial.eval x), RingHom.ker_isPrime _⟩

/-- The induced topology on the points over the coefficient field. -/
noncomputable def MalevPinesRationalPoints.rationalZariski (F : Type*) [Field F] :
    TopologicalSpace (MalevPinesRationalPoints.Points F) :=
  TopologicalSpace.induced MalevPinesRationalPoints.pointToPrime inferInstance

/-- Malev–Pines Conjecture 13, arXiv:2006.04517v1, for rational-point images. -/
def wishpool_target_prop : Prop :=
  ∀ (F : Type) [Field F] {ι : Type}
      (s : Finset ι) (m : ι → MalevPinesRationalPoints.Monomial) (c : ι → F) (d : ℕ),
    (∀ i ∈ s, (m i).degree = d) →
    s.sum c ≠ 0 →
    @Dense (MalevPinesRationalPoints.Points F) (MalevPinesRationalPoints.rationalZariski F)
      (Set.range (MalevPinesRationalPoints.evaluate s m c))
