module

public import ThermalCrystals.CountCutoffFunctions
public import ThermalCrystals.SmoothMultiplierKinetic

/-! # The cutoff on configurations

The cutoff is a product of three smooth functions of configurations: one of the smoothed count in
the inner ball, which stays positive below the threshold, one of the smoothed count in the outer
ball, which vanishes at high counts, and one that vanishes unless the strip around the sphere is
almost empty. Its first and diagonal second derivatives in the electron positions follow from the
sum, chain and product rules. -/

@[expose] public noncomputable section
open MeasureTheory Finset Set
open scoped ContDiff Classical
namespace ThermalCrystals.RadialCountCutoff
open SmoothMultiplier
variable {N : ℕ} {S : Lattice}

def electronProfile (f : C(Cell,ℝ)) (i : Fin N) : Rep N :=
  ⟨fun x => f (x i).1, f.continuous.comp (continuous_fst.comp (continuous_apply i))⟩

/-- The smoothed count `∑_i f(x_i)`. -/
def profileCount (f : C(Cell,ℝ)) : Rep N := ∑ i, electronProfile f i

theorem profileCount_value (f : C(Cell,ℝ)) (x : SectorConfig N) :
    profileCount f x = ∑ i, f (x i).1 := by simp [profileCount, electronProfile, ContinuousMap.sum_apply]

/-- The first and diagonal second derivatives of the smoothed count. -/
def profileCountJet (χ : WeightedDerivatives.Profile S) : Derivatives S (profileCount (N:=N) χ.val) where
  d i j := electronProfile (χ.d j) i
  dd i j := electronProfile (χ.dd j) i
  first i j := by
    classical
    intro x t
    let X := fun r => sectorDisplace S (sectorAxis i j r) x
    have der (k : Fin N) : HasDerivAt (fun r => electronProfile χ.val k (X r))
        (if k=i then electronProfile (χ.d j) i (X t) else 0) t := by
      by_cases hk : k=i
      · subst k
        simpa [electronProfile,X,sectorDisplace,sectorAxis] using χ.deriv j (x i).1 t
      · simpa [electronProfile,X,sectorDisplace,sectorAxis,Pi.single_eq_of_ne hk,hk] using
          (hasDerivAt_const t (χ.val (toCell (toCoord S (0 : Phys))+(x k).1)))
    change HasDerivAt (fun r => profileCount χ.val (X r)) (electronProfile (χ.d j) i (X t)) t
    simpa [profileCount,ContinuousMap.sum_apply] using (HasDerivAt.fun_sum (u:=univ) fun k _ => der k)
  second i j := by
    intro x t
    change HasDerivAt (fun r => electronProfile (χ.d j) i (sectorDisplace S (sectorAxis i j r) x))
      (electronProfile (χ.dd j) i (sectorDisplace S (sectorAxis i j t) x)) t
    simpa [electronProfile,sectorDisplace,sectorAxis] using χ.deriv₂ j (x i).1 t

/-- A continuous function of a continuous function of the configuration. -/
def mapRep (h : ℝ → ℝ) (ch : Continuous h) (g : Rep N) : Rep N :=
  ⟨fun x => h (g x),ch.comp g.continuous⟩

/-- The chain rule for first and diagonal second derivatives. -/
def scalarJet {g : Rep N} (D : Derivatives S g) {h : ℝ → ℝ} (ch : ContDiff ℝ ∞ h) :
    Derivatives S (mapRep h ch.continuous g) :=
  let c₁ : ContDiff ℝ ∞ (deriv h) := (contDiff_infty_iff_deriv.mp ch).2
  let c₂ : ContDiff ℝ ∞ (deriv (deriv h)) := (contDiff_infty_iff_deriv.mp c₁).2
  { d := fun i j => mapRep (deriv h) c₁.continuous g * D.d i j
    dd := fun i j => mapRep (deriv (deriv h)) c₂.continuous g * D.d i j * D.d i j +
      mapRep (deriv h) c₁.continuous g * D.dd i j
    first := fun i j x t => ((ch.differentiable (by simp)) _).hasDerivAt.comp t (D.first i j x t)
    second := fun i j x t =>
      (((c₁.differentiable (by simp)) _).hasDerivAt.comp t (D.first i j x t)).mul (D.second i j x t) }

/-- The product rule for first and diagonal second derivatives. -/
def productJet {g h : Rep N} (A : Derivatives S g) (B : Derivatives S h) :
    Derivatives S (g*h) where
  d i j := A.d i j*h + g*B.d i j
  dd i j := (A.dd i j*h+A.d i j*B.d i j) + (A.d i j*B.d i j+g*B.dd i j)
  first i j x t := (A.first i j x t).mul (B.first i j x t)
  second i j x t := ((A.second i j x t).mul (B.first i j x t)).add
    ((A.first i j x t).mul (B.second i j x t))

theorem cap_smooth (b : ℝ) : ContDiff ℝ ∞ (upperCountCutoff b) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const b))

/-- The cutoff: the product of a function of the count in the inner ball, an upper bound of the
count in the outer ball, and a function of the count in the strip. The last factor is one up to
the value `1/4` and zero from `1/2`. -/
def cutoff (K α b : ℝ) (χ ξ ρ : WeightedDerivatives.Profile S) : Rep N :=
  mapRep _ (lowerCountCutoff_smooth K α).continuous (profileCount χ.val) *
    mapRep _ (cap_smooth b).continuous (profileCount ξ.val) *
    mapRep _ (cap_smooth (1/4)).continuous (profileCount ρ.val)

/-- The first and diagonal second derivatives of the cutoff. -/
def derivatives (K α b : ℝ) (χ ξ ρ : WeightedDerivatives.Profile S) :
    Derivatives S (cutoff (N := N) K α b χ ξ ρ) :=
  productJet (productJet (scalarJet (profileCountJet χ) (lowerCountCutoff_smooth K α))
    (scalarJet (profileCountJet ξ) (cap_smooth b)))
    (scalarJet (profileCountJet ρ) (cap_smooth (1/4)))

theorem symmetric (K α b : ℝ) (χ ξ ρ : WeightedDerivatives.Profile S)
    (x : SectorConfig N) (σ : Equiv.Perm (Fin N)) :
    cutoff K α b χ ξ ρ (x ∘ σ) = cutoff K α b χ ξ ρ x := by
  have inv (f : C(Cell,ℝ)) : profileCount f (x ∘ σ) = profileCount f x := by
    simpa [profileCount, electronProfile, ContinuousMap.sum_apply] using Equiv.sum_comp σ (fun i => f (x i).1)
  change lowerCountCutoff K α (profileCount χ.val (x ∘ σ)) * upperCountCutoff b (profileCount ξ.val (x ∘ σ)) *
      upperCountCutoff (1/4) (profileCount ρ.val (x ∘ σ)) = _
  rw [inv, inv, inv]
  rfl

theorem abs_le_one {K α b : ℝ} (hK : 0 ≤ K) (χ ξ ρ : WeightedDerivatives.Profile S)
    (x : SectorConfig N) : |cutoff K α b χ ξ ρ x| ≤ 1 := by
  have unit (a n : ℝ) : |upperCountCutoff a n| ≤ 1 := by
    unfold upperCountCutoff
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hl := lowerCountCutoff_bounds (α := α) hK (profileCount χ.val x)
  change |lowerCountCutoff K α _ * upperCountCutoff b _ * upperCountCutoff (1/4) _| ≤ 1
  rw [abs_mul, abs_mul, abs_of_nonneg hl.1.le]
  exact (mul_le_of_le_one_right (mul_nonneg hl.1.le (abs_nonneg _)) (unit _ _)).trans
    ((mul_le_of_le_one_right hl.1.le (unit _ _)).trans hl.2)

end ThermalCrystals.RadialCountCutoff
