import ThermalCrystals.Ground.GroundWardForceStress

/-!
# The finite measured Ward balance of a ground ensemble

Ground twin of the warm files `SharedWardMeasuredMode`, `SharedWardFiniteMeasured`,
`SharedFoldedDensityNuclear` and of `eventual_signed_of_hessian_and_forces`
(`SharedWardPhysicalPassage`). The analytic steps `signed_finite_cell_budget`,
`ward_remainder_of_mean_bound` and `nuclear_density_gradient_bound` are state-agnostic and are
reused unchanged.

* `GroundCell.measured_signed_ward_mode`: the signed stationarity identity at a primitive mode.
* `GroundCell.signed_mean_of_electronic_forces`: the `L³` bound on the signed Ward means.
* `GroundUniformElectronicForce`: ground twin of `UniformElectronicForce`.
* `groundSignedWardEstimates_of_hessian_and_forces`: `GroundSignedWardEstimates M V` from the
  uniform ground Hessian, the uniform ground stress divergence and the uniform ground
  electronic force (ground twin of `eventual_signed_of_hessian_and_forces`).
-/

noncomputable section
open MeasureTheory Filter Complex
open scoped ENNReal ComplexConjugate

namespace ThermalCrystals.Ground
open PhysicalBoundary SharedWard

variable {L : Lattice} {M : NeutralMotif L} {l : ℕ} {hl : 1 ≤ l}
local notation "Mode" => Fin 3 → ℤ
local notation "N" => M.q*l^3
local notation "S" => L.supercell l hl
local notation "p₀" => ENNReal.ofReal (3/2:ℝ)

/-! ## The signed stationarity identity at a primitive mode -/

/-- The signed stationarity identity of the ground ensemble at a primitive mode: the Ward
mode of the folded ground density is four times the sum of the stress, electronic and
nuclear gradient coefficients (ground twin of `GibbsCell.measured_signed_ward_mode`). -/
theorem GroundCell.measured_signed_ward_mode (E : GroundCell M l hl) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, E.primitiveDensity x ≤ U)
    (hd : MemH1 (fun y => (E.primitiveDensity y:ℂ))) {V : Cell → ℝ} (hV : MemLp V 2 μcell)
    (m : Mode) (j : Fin 3) (stress electronic : Cell → ℂ)
    (hs : E.wardStressDivergence m j = (L.vol:ℂ)*coeff stress m)
    (he : HasSum (fun t => E.wardLevelRow m j t (fun _ => coulomb M l hl E.cell.green) +
      E.wardLevelRow m j t (fun i x => V (l • (x i).1))) (-((L.vol:ℂ)*coeff electronic m))) :
    let D := Quotient.covGrad L 0 hd j
    (I*(L.momentum 0 m j:ℂ))*wardMode L V E.primitiveDensity m =
      4*(coeff stress m + coeff electronic m + coeff (fun x => (V x:ℂ)*D x) m) := by
  intro D
  have stat := E.ward_balance m j
  let d := coeff (fun y => (E.primitiveDensity y:ℂ)) m
  let v := coeff (fun y => ((V y*E.primitiveDensity y:ℝ):ℂ)) m
  let p := I*(L.momentum 0 (-m) j:ℂ)
  have total : HasSum (fun t => E.wardLevelRow m j t (fun _ => coulomb M l hl E.cell.green))
      (E.wardStressDivergence m j - (p*(L.kin 0 (-m):ℂ)/2)*((L.vol:ℂ)*d)) := by
    apply stat.congr_fun
    intro t
    simp only [GroundCell.wardLevelRow,Complex.ofReal_mul,mul_assoc]
  have bare := E.bare_nuclear_force cap E.kinetic_summable hd hV m j
  have both := (total.add bare).unique he
  change E.wardStressDivergence m j - (p*(L.kin 0 (-m):ℂ)/2)*((L.vol:ℂ)*d) +
    (p*((L.vol:ℂ)*v) + (L.vol:ℂ)*coeff (fun x => (V x:ℂ)*D x) m) = _ at both
  rw [hs] at both
  have neg : p = -(I*(L.momentum 0 m j:ℂ)) := by simp [p,primitive_momentum_neg]
  have kn : L.kin 0 (-m) = L.kin 0 m := by
    simp only [Lattice.kin,primitive_momentum_neg,Pi.neg_apply,neg_sq]
  rw [neg,kn] at both
  rw [wardMode_four,Lattice.lapSymbol,Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_ofNat]
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (vol_pos L).ne')
  change (L.vol:ℂ)*((I*_) * (-(2 * (L.kin 0 m:ℂ))*d+4*v)) = _
  linear_combination -4*both


/-- The signed Ward means of the folded ground density are bounded in `L³` by the density
ceiling and the `L^(3/2)` budget of the stress, the electronic force and the nuclear gradient
term (ground twin of `GibbsCell.signed_mean_of_electronic_forces`). -/
theorem GroundCell.signed_mean_of_electronic_forces (E : GroundCell M l hl) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, E.primitiveDensity x ≤ U) {V : Cell → ℝ} (hV : MemLp V 2 μcell)
    (hd : MemH1 (fun y => (E.primitiveDensity y:ℂ))) (stress electronic : Fin 3 → Cell → ℂ)
    (hs : ∀ j, MemLp (stress j) p₀ μcell) (he : ∀ j, MemLp (electronic j) p₀ μcell)
    (hn : ∀ j, MemLp (fun x => (V x:ℂ)*Quotient.covGrad L 0 hd j x) p₀ μcell)
    {H : ℝ} (budget : (∑ j, (lpNorm (stress j) p₀ μcell + lpNorm (electronic j) p₀ μcell +
      lpNorm (fun x => (V x:ℂ)*Quotient.covGrad L 0 hd j x) p₀ μcell)) ≤ H)
    (stressTrace : ∀ m : Mode, m ≠ 0 → ∀ j, E.wardStressDivergence m j = (L.vol:ℂ)*coeff (stress j) m)
    (pairTrace : ∀ m : Mode, m ≠ 0 → ∀ j, HasSum (fun t =>
      E.wardLevelRow m j t (fun _ => coulomb M l hl E.cell.green) +
      E.wardLevelRow m j t (fun i x => V (l • (x i).1))) (-((L.vol:ℂ)*coeff (electronic j) m)))
    (k : ℕ) :
    eLpNorm (signedWardMean L V E.primitiveDensity k) 3 μcell ≤ ENNReal.ofReal
      (4*U*(∫ x, |V x| ∂μcell) +
        (fourier_h1_lpNorm_six.choose*Real.sqrt (7*BottomLower.groundPoincareConst L+(kinCoercConst L)⁻¹))*(4*H)) := by
  have absCap : ∀ᵐ x ∂μcell, |E.primitiveDensity x| ≤ U := cap.mono fun x hx => by
    rwa [abs_of_nonneg (show 0 ≤ E.primitiveDensity x from ENNReal.toReal_nonneg)]
  have bounded : MemLp E.primitiveDensity ∞ μcell := MemLp.of_bound E.measurable_primitiveDensity.aestronglyMeasurable
    U absCap
  apply signed_finite_cell_budget L hV bounded absCap stress electronic _ hs he hn budget _ k
  intro m hm j
  exact E.measured_signed_ward_mode cap hd hV m j _ _ (stressTrace m hm j) (pairTrace m hm j)

/-! ## The nuclear gradient term from the tagged Hessian -/

/-- Uniform ceiling and nuclear gradient term for the folded ground density, from the
intensive tagged Hessian (ground twin of `folded_nuclear_force_of_intensive_hessian`). -/
theorem ground_folded_nuclear_force_of_hessian (L : Lattice) (M : NeutralMotif L) (H : ℝ)
    {V : Cell → ℝ} (hV : MemLp V 2 μcell) :
    ∃ U K : ℝ, ∀ {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl),
      Summable E.tagHessianCost → (∑' t, E.tagHessianCost t) ≤ H →
      ∃ hd : MemH1 (fun x => (E.primitiveDensity x:ℂ)),
        (∀ᵐ x ∂μcell, |E.primitiveDensity x| ≤ U) ∧ ∀ j : Fin 3,
          let F (x : Cell) := (V x:ℂ)*Quotient.covGrad L 0 hd j x
          MemLp F (ENNReal.ofReal (3/2)) μcell ∧ lpNorm F (ENNReal.ofReal (3/2)) μcell ≤ K := by
  obtain ⟨U,K,regular⟩ := ground_folded_density_of_hessian L M H
  obtain ⟨A,gradient⟩ := nuclear_density_gradient_bound L
  refine ⟨U, lpNorm V 2 μcell * (|A| * (|U| + |K|)), ?_⟩
  intro l hl E hc hb
  obtain ⟨D,g,ae,cap,lap,hg,ng⟩ := regular E hc hb
  have hD : MemLp (D : Cell → ℝ) 2 μcell := D.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hd := hD.ae_eq ae.symm
  have nd : lpNorm E.primitiveDensity 2 μcell ≤ |U| := by
    rw [←toReal_eLpNorm,eLpNorm_congr_ae ae,toReal_eLpNorm]
    have b := lpNorm_mono_real (f:=(D : Cell → ℝ)) (μ:=μcell) (memLp_const (p:=2) U)
      (fun x => (cap x : ‖D x‖ ≤ U))
    simpa [lpNorm_const' (by norm_num : (2:ℝ≥0∞) ≠ 0) (by simp),probReal_univ] using b
  refine ⟨Quotient.memH1_of_isLaplacian_L2 L lap hd hg,ae.mono fun x hx => hx ▸ cap x,?_⟩
  intro j
  obtain ⟨hf,b⟩ := gradient hV hd hg lap j
  refine ⟨hf,b.trans (mul_le_mul_of_nonneg_left ?_ lpNorm_nonneg)⟩
  exact mul_le_mul (le_abs_self A) (add_le_add nd (ng.trans (le_abs_self K)))
    (add_nonneg lpNorm_nonneg lpNorm_nonneg) (abs_nonneg A)

/-! ## The ground signed Ward estimates from the Hessian and the forces -/

/-- **Ground uniform electronic force.** The folded electronic force of every ground ensemble
(Ward rows of the full Coulomb energy plus the rows of the positive multiplier `V`) is a
function in strong `L^(3/2)` with a size-independent bound. Ground twin of
`UniformElectronicForce`, with `E.weight` and `E.cell.ψ` in place of the canonical weights
and columns; no temperature enters. -/
def GroundUniformElectronicForce (M : NeutralMotif L) (V : Cell → ℝ) : Prop :=
  ∃ K : ℝ, ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (E : GroundCell M l hl),
    ∃ electronic : Fin 3 → Cell → ℂ, (∀ j, MemLp (electronic j) p₀ μcell) ∧
      (∑ j, lpNorm (electronic j) p₀ μcell) ≤ K ∧
      ∀ m : Fin 3 → ℤ, m ≠ 0 → ∀ j, HasSum (fun t =>
        E.wardLevelRow m j t (fun _ => coulomb M l hl E.cell.green) +
        E.wardLevelRow m j t (fun i x => V (l • (x i).1))) (-((L.vol:ℂ) * coeff (electronic j) m))

/-- **Ground signed Ward estimates from the Hessian and the forces.** The uniform ground
tagged Hessian, the uniform ground stress divergence and the uniform ground electronic force
for an `L²` multiplier `V` give `GroundSignedWardEstimates M V` (ground twin of
`eventual_signed_of_hessian_and_forces`). -/
theorem groundSignedWardEstimates_of_hessian_and_forces {M : NeutralMotif L}
    (hessian : GroundUniformTaggedHessian M) (stress : GroundUniformStressDivergence M)
    {V : Cell → ℝ} (hV : MemLp V 2 μcell) (force : GroundUniformElectronicForce M V) :
    GroundSignedWardEstimates M V := by
  obtain ⟨H,hH⟩ := hessian
  obtain ⟨Ks,hs⟩ := stress
  obtain ⟨Ke,he⟩ := force
  obtain ⟨U,K₀,nucl⟩ := ground_folded_nuclear_force_of_hessian L M H hV
  let Htot := Ks + Ke + 3*K₀
  refine ⟨U, 4*U*(∫ x, |V x| ∂μcell) +
    (fourier_h1_lpNorm_six.choose*Real.sqrt (7*BottomLower.groundPoincareConst L+(kinCoercConst L)⁻¹))*
      (4*Htot), ?_⟩
  filter_upwards [hH, hs, he] with l h₁ h₂ h₃
  intro hl E
  obtain ⟨summ,bd⟩ := h₁ hl E
  obtain ⟨hd,cap,nuc⟩ := nucl E summ bd
  obtain ⟨St,hS,hSb,hSt⟩ := h₂ hl E
  obtain ⟨El,hE,hEb,hEt⟩ := h₃ hl E
  have cap' : ∀ᵐ x ∂μcell, E.primitiveDensity x ≤ U := cap.mono fun x hx => (le_abs_self _).trans hx
  have hn (j : Fin 3) : MemLp (fun x => (V x:ℂ)*Quotient.covGrad L 0 hd j x) p₀ μcell := (nuc j).1
  have nb (j : Fin 3) : lpNorm (fun x => (V x:ℂ)*Quotient.covGrad L 0 hd j x) p₀ μcell ≤ K₀ :=
    (nuc j).2
  have budget : (∑ j, (lpNorm (St j) p₀ μcell + lpNorm (El j) p₀ μcell +
      lpNorm (fun x => (V x:ℂ)*Quotient.covGrad L 0 hd j x) p₀ μcell)) ≤ Htot := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have n3 : (∑ j : Fin 3, lpNorm (fun x => (V x:ℂ)*Quotient.covGrad L 0 hd j x) p₀ μcell) ≤
        3*K₀ := by
      calc _ ≤ ∑ _j : Fin 3, K₀ := Finset.sum_le_sum fun j _ => nb j
        _ = 3*K₀ := by simp
    dsimp only [Htot]
    linarith
  have signed (k : ℕ) := E.signed_mean_of_electronic_forces cap' hV hd St El hS hE hn budget
    hSt hEt k
  have hdinf : MemLp E.primitiveDensity ∞ μcell :=
    MemLp.of_bound E.measurable_primitiveDensity.aestronglyMeasurable U
      (cap.mono fun x hx => by rwa [Real.norm_eq_abs])
  obtain ⟨R,hR,hRK,lap⟩ := ward_remainder_of_mean_bound L hV hdinf signed
  exact ⟨cap',R,hR,hRK,lap⟩

end ThermalCrystals.Ground
