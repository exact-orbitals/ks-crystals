import ThermalCrystals.SharedCountGate
import ThermalCrystals.SmoothGateKinetic

/-!
# The smooth radial gate on a physical spin configuration

The sum, chain and product rules for physical coordinate translations are from
`DirectCountGateGraph.lean` at `1837432bc9f1702b8e26ef2676e216670727af13`.
The lower gate here stays positive below the crowd threshold and the cap
term is charged only at its upper transition.
-/

noncomputable section
open MeasureTheory Finset Set
open scoped ContDiff Classical
namespace ThermalCrystals.RadialCountGate
open GateKinetic
variable {N : ℕ} {S : Lattice}

private def tag (f : C(Cell,ℝ)) (i : Fin N) : Rep N :=
  ⟨fun x => f (x i).1, f.continuous.comp (continuous_fst.comp (continuous_apply i))⟩

def profileCount (f : C(Cell,ℝ)) : Rep N := ∑ i, tag f i

theorem profileCount_value (f : C(Cell,ℝ)) (x : SectorConfig N) :
    profileCount f x = ∑ i, f (x i).1 := by simp [profileCount, tag, ContinuousMap.sum_apply]

def profileCountJet (χ : WardPilot.Profile S) : Derivatives S (profileCount (N:=N) χ.val) where
  d i j := tag (χ.d j) i
  dd i j := tag (χ.dd j) i
  first i j := by
    classical
    intro x t
    let X := fun r => sectorDisplace S (sectorAxis i j r) x
    have der (k : Fin N) : HasDerivAt (fun r => tag χ.val k (X r))
        (if k=i then tag (χ.d j) i (X t) else 0) t := by
      by_cases hk : k=i
      · subst k
        simpa [tag,X,sectorDisplace,sectorAxis] using χ.deriv j (x i).1 t
      · simpa [tag,X,sectorDisplace,sectorAxis,Pi.single_eq_of_ne hk,hk] using
          (hasDerivAt_const t (χ.val (toCell (toCoord S (0 : Phys))+(x k).1)))
    change HasDerivAt (fun r => profileCount χ.val (X r)) (tag (χ.d j) i (X t)) t
    simpa [profileCount,ContinuousMap.sum_apply] using (HasDerivAt.fun_sum (u:=univ) fun k _ => der k)
  second i j := by
    intro x t
    change HasDerivAt (fun r => tag (χ.d j) i (sectorDisplace S (sectorAxis i j r) x))
      (tag (χ.dd j) i (sectorDisplace S (sectorAxis i j t) x)) t
    simpa [tag,sectorDisplace,sectorAxis] using χ.deriv₂ j (x i).1 t

/-- Compose a continuous scalar function with a configuration multiplier. -/
def mapRep (h : ℝ → ℝ) (ch : Continuous h) (g : Rep N) : Rep N :=
  ⟨fun x => h (g x),ch.comp g.continuous⟩

/-- Physical first and diagonal second derivatives after smooth scalar composition. -/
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

/-- Product rule for first and diagonal second physical derivatives. -/
def productJet {g h : Rep N} (A : Derivatives S g) (B : Derivatives S h) :
    Derivatives S (g*h) where
  d i j := A.d i j*h + g*B.d i j
  dd i j := (A.dd i j*h+A.d i j*B.d i j) + (A.d i j*B.d i j+g*B.dd i j)
  first i j x t := (A.first i j x t).mul (B.first i j x t)
  second i j x t := ((A.second i j x t).mul (B.first i j x t)).add
    ((A.first i j x t).mul (B.second i j x t))

theorem cap_smooth (b : ℝ) : ContDiff ℝ ∞ (upperCountGate b) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const b))

/-- One physical multiplier for the lower count, outer cap and collar profile.
Its last factor is one through collar mass 1/4 and zero from mass 1/2. -/
def gate (K α b : ℝ) (χ ξ ρ : WardPilot.Profile S) : Rep N :=
  mapRep _ (lowerCountGate_smooth K α).continuous (profileCount χ.val) *
    mapRep _ (cap_smooth b).continuous (profileCount ξ.val) *
    mapRep _ (cap_smooth (1/4)).continuous (profileCount ρ.val)

/-- Periodic first and diagonal second derivatives of the physical multiplier.
These are the data consumed by the physical kinetic localization theorem. -/
def derivatives (K α b : ℝ) (χ ξ ρ : WardPilot.Profile S) :
    Derivatives S (gate (N := N) K α b χ ξ ρ) :=
  productJet (productJet (scalarJet (profileCountJet χ) (lowerCountGate_smooth K α))
    (scalarJet (profileCountJet ξ) (cap_smooth b)))
    (scalarJet (profileCountJet ρ) (cap_smooth (1/4)))

theorem symmetric (K α b : ℝ) (χ ξ ρ : WardPilot.Profile S)
    (x : SectorConfig N) (σ : Equiv.Perm (Fin N)) :
    gate K α b χ ξ ρ (x ∘ σ) = gate K α b χ ξ ρ x := by
  have inv (f : C(Cell,ℝ)) : profileCount f (x ∘ σ) = profileCount f x := by
    simpa [profileCount, tag, ContinuousMap.sum_apply] using Equiv.sum_comp σ (fun i => f (x i).1)
  change lowerCountGate K α (profileCount χ.val (x ∘ σ)) * upperCountGate b (profileCount ξ.val (x ∘ σ)) *
      upperCountGate (1/4) (profileCount ρ.val (x ∘ σ)) = _
  rw [inv, inv, inv]
  rfl

theorem abs_le_one {K α b : ℝ} (hK : 0 ≤ K) (χ ξ ρ : WardPilot.Profile S)
    (x : SectorConfig N) : |gate K α b χ ξ ρ x| ≤ 1 := by
  have unit (a n : ℝ) : |upperCountGate a n| ≤ 1 := by
    unfold upperCountGate
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hl := lowerCountGate_bounds (α := α) hK (profileCount χ.val x)
  change |lowerCountGate K α _ * upperCountGate b _ * upperCountGate (1/4) _| ≤ 1
  rw [abs_mul, abs_mul, abs_of_nonneg hl.1.le]
  exact (mul_le_of_le_one_right (mul_nonneg hl.1.le (abs_nonneg _)) (unit _ _)).trans
    ((mul_le_of_le_one_right hl.1.le (unit _ _)).trans hl.2)

end ThermalCrystals.RadialCountGate
