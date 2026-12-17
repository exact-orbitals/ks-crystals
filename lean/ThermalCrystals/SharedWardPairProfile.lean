import ThermalCrystals.SharedWardScalarIntegration
import ThermalCrystals.DirectCountPhysicalProfile

/-! Differentiating an oriented unordered-pair kernel in either tag.
All tests use the physical Cartesian axes and keep the spin labels fixed. -/
noncomputable section
open MeasureTheory Complex
open scoped ComplexConjugate
namespace ThermalCrystals.SharedWard
variable {N : ℕ}

/-- The sign is positive for the first coordinate of the relative position,
negative for the second coordinate, and zero for spectator translations. -/
def pairSign (i j t : Fin N) : ℝ := if t=i then 1 else if t=j then -1 else 0

def pairProfile (i j : Fin N) (f : C(Cell,ℝ)) : C(SectorConfig N,ℝ) :=
  ⟨fun q => f ((q i).1-(q j).1), f.continuous.comp (by fun_prop)⟩

private theorem pair_shift (S : Lattice) (i j t : Fin N) (ne : j ≠ i) (a : Fin 3) (r : ℝ)
    (x : SectorConfig N) :
    (sectorDisplace S (sectorAxis t a r) x i).1 - (sectorDisplace S (sectorAxis t a r) x j).1 =
      toCell (toCoord S ((pairSign i j t*r) • EuclideanSpace.single a 1)) + ((x i).1-(x j).1) := by
  have z : toCell (toCoord S (0:Phys)) = 0 := by change toCell (S.A⁻¹.mulVec 0) = 0; rw [Matrix.mulVec_zero]; rfl
  have neg (v : Phys) : toCell (toCoord S (-v)) = -toCell (toCoord S v) := by rw [show toCoord S (-v) = -toCoord S v from Matrix.mulVec_neg _ _]; rfl
  simp only [sectorDisplace,sectorAxis]
  by_cases ti : t=i
  · subst t
    simp only [show pairSign i j i = 1 by simp [pairSign],one_mul,Pi.single_eq_same,Pi.single_eq_of_ne ne,z,zero_add]
    abel
  · by_cases tj : t=j
    · subst t
      simp only [show pairSign i j j = -1 by simp [pairSign,ne],neg_one_mul,neg_smul,Pi.single_eq_same,
        Pi.single_eq_of_ne ne.symm,z,neg,zero_add]
      abel
    · simp only [show pairSign i j t = 0 by simp [pairSign,ti,tj],zero_mul,zero_smul,Pi.single_eq_of_ne (Ne.symm ti),
        Pi.single_eq_of_ne (Ne.symm tj),z,zero_add]

private theorem pair_along (S : Lattice) (i j t : Fin N) (ne : j ≠ i) (a : Fin 3)
    (f g : C(Cell,ℝ)) (der : ∀ (x : Cell) (s : ℝ), HasDerivAt (fun r => f
      (toCell (toCoord S (r • EuclideanSpace.single a 1)) + x))
      (g (toCell (toCoord S (s • EuclideanSpace.single a 1)) + x)) s) :
    WardPilot.Along S t a (pairProfile i j f) (pairSign i j t • pairProfile i j g) := by
  intro x s
  let pos r := (sectorDisplace S (sectorAxis t a r) x i).1 - (sectorDisplace S (sectorAxis t a r) x j).1
  change HasDerivAt (fun r => f (pos r)) (pairSign i j t * g (pos s)) s
  dsimp only [pos]
  simp_rw [pair_shift S i j t ne a]
  have h := (der ((x i).1-(x j).1) (pairSign i j t*s)).comp s ((hasDerivAt_id s).const_mul (pairSign i j t))
  convert (by simpa only [one_mul,mul_one,Function.comp_def,id_eq] using h) using 1; ring

/-- The exact first and second derivatives of the regularized pair potential,
including the vanishing derivatives in every spectator direction. -/
def pairProfileDerivatives (S : Lattice) (i j : Fin N) (ne : j ≠ i) (P : WardPilot.Profile S) :
    GateKinetic.Derivatives S (pairProfile i j P.val) where
  d t a := pairSign i j t • pairProfile i j (P.d a)
  dd t a := pairSign i j t • (pairSign i j t • pairProfile i j (P.dd a))
  first t a := pair_along S i j t ne a _ _ (P.deriv a)
  second t a x s := (pair_along S i j t ne a _ _ (P.deriv₂ a) x s).const_mul _

/-- The signed regularized pair-force identity on the actual H² graph vector. -/
theorem pair_profile_ward (S : Lattice) (i j t : Fin N) (ne : j ≠ i) (a : Fin 3) (k : Fin 3 → ℤ)
    (P : WardPilot.Profile S) (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u) :
    let D := WardPilot.first S u t a
    let x := fun q : SectorConfig N => (q i).1-(q j).1
    (∫ q, (P.val (x q):ℂ) * tagMode t k q *
      (I * (S.momentum 0 k a : ℂ) * (conj (u q)*u q) + conj (D q)*u q + conj (u q)*D q)
      ∂fermionConfigMeasure S N) =
    -(∫ q, ((pairSign i j t * P.d a (x q):ℝ):ℂ)*tagMode t k q*(conj (u q)*u q)
      ∂fermionConfigMeasure S N) :=
  scalar_force_ibp S t a k u hu (pairProfileDerivatives S i j ne P)

end ThermalCrystals.SharedWard
