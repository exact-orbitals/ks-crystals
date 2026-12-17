import ThermalCrystals.SharedWardFiniteMeasured
import ThermalCrystals.SharedFoldedDensityNuclear
import ThermalCrystals.SharedTaggedHessianKineticSum
import ThermalCrystals.EventualGibbsWard
import ThermalCrystals.SharedCountTail
import ThermalCrystals.SharedCountBall
import ThermalCrystals.SharedTaggedHessianAbsorption

/-! # Physical Gibbs–Ward passage from finite-cell estimates

The signed Ward limit along every specified subsequence follows from three
size-uniform estimates for the actual Gibbs columns of the given motif:
the intensive tagged Hessian trace, the folded kinetic stress divergence and
the folded electronic force, together with the spectator floor readouts.
The density ceiling, the density `H¹` witness, the nuclear force term and
the canonical kinetic series are derived here from the Hessian budget.

The positive density floor enters as the named proposition `EventualSpectatorReadouts`. -/
noncomputable section
open MeasureTheory Filter Complex
open scoped ENNReal
namespace ThermalCrystals.PhysicalBoundary
open SharedWard
local notation "p₀" => ENNReal.ofReal (3/2:ℝ)

/-- Item (a): the per-primitive-cell trace of all diagonal Cartesian tagged
second derivatives of the actual Gibbs columns is bounded independently of
the supercell size. -/
def UniformTaggedHessian (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) : Prop :=
  ∃ H : ℝ, ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl),
    Summable B.tagHessianCost ∧ (∑' t, B.tagHessianCost t) ≤ H

/-- The localized absorption inequality behind item (a): on a physical window
of fixed mass `m` and collar of mass at most `d`, the window-averaged tagged
Hessian of every finite Gibbs truncation is at most `A + D √(collar Hessian)`.
The window profiles may depend on the supercell; the constants may not. -/
def TaggedHessianLocalAbsorption (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) : Prop :=
  ∃ m d A D : ℝ, 0 < m ∧ 0 < d ∧ 0 ≤ D ∧ ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl),
    ∃ core collar : Cell → ℝ, Measurable core ∧ Measurable collar ∧
      (∀ x, core x ∈ Set.Icc (0:ℝ) 1) ∧ (∀ x, collar x ∈ Set.Icc (0:ℝ) 1) ∧
      m ≤ (∫ z, core z ∂cellMeasure (Λ.supercell l hl)) ∧
      (∫ z, collar z ∂cellMeasure (Λ.supercell l hl)) ≤ d ∧
      ∀ J, ∀ᵐ z ∂cellMeasure (Λ.supercell l hl),
        TaggedHessian.windowHessian (Λ.supercell l hl) (Finset.range J) (canonicalGibbs B.levels) B.ψ core z ≤
          A + D*Real.sqrt (TaggedHessian.windowHessian (Λ.supercell l hl) (Finset.range J)
            (canonicalGibbs B.levels) B.ψ collar z)

/-- Local absorption gives the intensive tagged Hessian bound. -/
theorem uniformTaggedHessian_of_local_absorption {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    (absorb : TaggedHessianLocalAbsorption Λ M β) : UniformTaggedHessian Λ M β := by
  obtain ⟨m,d,A,D,hm,hd,hD,ev⟩ := absorb
  refine ⟨2*Λ.vol/m*(A+D^2*d/(2*m)), ev.mono fun l h hl B => ?_⟩
  obtain ⟨core,collar,mc,md,cv,dv,small,large,paid⟩ := h hl B
  exact B.absorb_translated_hessian core collar mc md cv dv hm hd hD small large paid

/-- The folded kinetic stress divergence of the actual Gibbs columns is a
function in strong `L^(3/2)` with a size-independent bound. -/
def UniformStressDivergence (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) : Prop :=
  ∃ K : ℝ, ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl),
    ∃ stress : Fin 3 → Cell → ℂ, (∀ j, MemLp (stress j) p₀ μcell) ∧
      (∑ j, lpNorm (stress j) p₀ μcell) ≤ K ∧
      ∀ m : Fin 3 → ℤ, m ≠ 0 → ∀ j,
        B.wardStressDivergence m j = (Λ.vol:ℂ) * coeff (stress j) m

/-- Items (b) and (c): the folded electronic force of the actual Gibbs
columns (short pair force, long force and the bare nuclear multiplier `V`)
is a function in strong `L^(3/2)` with a size-independent bound. -/
def UniformElectronicForce (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) (V : Cell → ℝ) : Prop :=
  ∃ K : ℝ, ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl),
    ∃ electronic : Fin 3 → Cell → ℂ, (∀ j, MemLp (electronic j) p₀ μcell) ∧
      (∑ j, lpNorm (electronic j) p₀ μcell) ≤ K ∧
      ∀ m : Fin 3 → ℤ, m ≠ 0 → ∀ j, HasSum (fun t =>
        B.wardLevelRow m j t (fun _ => coulomb M l hl B.green) +
        B.wardLevelRow m j t (fun i x => V (l • (x i).1))) (-((Λ.vol:ℂ) * coeff (electronic j) m))

/-- The eventual finite-cell input of `gibbsWardPassage_of_eventual_signed_and_spectator`
for one nuclear multiplier, from the Hessian, stress and force estimates. -/
theorem eventual_signed_of_hessian_and_forces {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    (hessian : UniformTaggedHessian Λ M β) (stress : UniformStressDivergence Λ M β)
    {V : Cell → ℝ} (hV : MemLp V 2 μcell) (force : UniformElectronicForce Λ M β V) :
    ∃ U K : ℝ, ∀ᶠ l : ℕ in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl),
      (∀ᵐ x ∂μcell, B.primitiveDensity x ≤ U) ∧
      ∃ R : Cell → ℝ, MemLp R 3 μcell ∧ eLpNorm R 3 μcell ≤ ENNReal.ofReal K ∧
        IsLaplacian Λ B.primitiveDensity (fun x => R x - 4*V x*B.primitiveDensity x) := by
  obtain ⟨H,hH⟩ := hessian
  obtain ⟨Ks,hs⟩ := stress
  obtain ⟨Ke,he⟩ := force
  obtain ⟨U,K₀,nucl⟩ := folded_nuclear_force_of_intensive_hessian Λ M H hV
  let Htot := Ks + Ke + 3*K₀
  refine ⟨U, 4*U*(∫ x, |V x| ∂μcell) +
    (fourier_h1_lpNorm_six.choose*Real.sqrt (7*BottomLower.groundPoincareConst Λ+(kinCoercConst Λ)⁻¹))*
      (4*Htot), ?_⟩
  filter_upwards [hH, hs, he] with l h₁ h₂ h₃
  intro hl B
  obtain ⟨summ,bd⟩ := h₁ hl B
  obtain ⟨hd,cap,nuc⟩ := nucl B summ bd
  obtain ⟨S,hS,hSb,hSt⟩ := h₂ hl B
  obtain ⟨E,hE,hEb,hEt⟩ := h₃ hl B
  have cap' : ∀ᵐ x ∂μcell, B.primitiveDensity x ≤ U := cap.mono fun x hx => (le_abs_self _).trans hx
  have ek := B.kinetic_summable_of_hessian summ
  have hn (j : Fin 3) : MemLp (fun x => (V x:ℂ)*Quotient.covGrad Λ 0 hd j x) p₀ μcell := (nuc j).1
  have nb (j : Fin 3) : lpNorm (fun x => (V x:ℂ)*Quotient.covGrad Λ 0 hd j x) p₀ μcell ≤ K₀ :=
    (nuc j).2
  have budget : (∑ j, (lpNorm (S j) p₀ μcell + lpNorm (E j) p₀ μcell +
      lpNorm (fun x => (V x:ℂ)*Quotient.covGrad Λ 0 hd j x) p₀ μcell)) ≤ Htot := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have n3 : (∑ j : Fin 3, lpNorm (fun x => (V x:ℂ)*Quotient.covGrad Λ 0 hd j x) p₀ μcell) ≤
        3*K₀ := by
      calc _ ≤ ∑ _j : Fin 3, K₀ := Finset.sum_le_sum fun j _ => nb j
        _ = 3*K₀ := by simp
    dsimp only [Htot]
    linarith
  have signed (k : ℕ) := B.signed_mean_of_electronic_forces cap' hV ek hd S E hS hE hn budget
    hSt hEt k
  have hdinf : MemLp B.primitiveDensity ∞ μcell :=
    MemLp.of_bound B.measurable_primitiveDensity.aestronglyMeasurable U
      (cap.mono fun x hx => by rwa [Real.norm_eq_abs])
  obtain ⟨R,hR,hRK,lap⟩ := ward_remainder_of_mean_bound Λ hV hdinf signed
  exact ⟨cap',R,hR,hRK,lap⟩

/-- **Physical Gibbs–Ward passage.** For every specified Gibbs limit measure
and every periodic Green function, the physical `WardLimit` exists once the
spectator readouts, the intensive tagged Hessian, the folded stress
divergence and the folded electronic force hold uniformly in the supercell. -/
theorem gibbsWardPassage_of_hessian_and_forces {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    (hβ : 0 < β) (floor : EventualSpectatorReadouts Λ M β)
    (hessian : UniformTaggedHessian Λ M β) (stress : UniformStressDivergence Λ M β)
    (force : ∀ G : Cell → ℝ, IsPeriodicGreen Λ G → MemLp G 2 μcell →
      UniformElectronicForce Λ M β (nuclear Λ M G)) :
    GibbsWardPassage Λ M β := by
  apply gibbsWardPassage_of_eventual_signed_and_spectator Λ M hβ floor
  intro G hG h₂
  exact eventual_signed_of_hessian_and_forces hessian stress (nuclear_l2 Λ M h₂) (force G hG h₂)

end ThermalCrystals.PhysicalBoundary
