import ThermalCrystals.Ground.TwoHoleTailPadEnergy
import ThermalCrystals.Ground.TwoHoleTailAssemblyXStep
import ThermalCrystals.Ground.TwoHoleTailPhysicalPadCutoff
import ThermalCrystals.Ground.TwoHoleTailPhysicalShiftMass
import ThermalCrystals.Ground.TwoHoleTailPhysicalGateFactor
import ThermalCrystals.Ground.TwoHoleTailPhysicalKineticFactor
import ThermalCrystals.Ground.TwoHoleTailPhysicalDriftSource
import ThermalCrystals.Ground.TwoHoleTailMaskedDriftGraph

/-!
# The literal wider pad for the physical paid drift

The reverse shift moves the transverse cutoff, not the spectator symbol.
Its cutoff derivative factors through the unshifted next weighted rung,
using the strict transverse margin and the division-free spectator factor.
The resulting kinetic bound pays the single Leibniz correction already
present in the normalized drift source.
-/

noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "μ" => (volume : Measure Phys)

private theorem norm_cutoff_derivative_of_factor {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (M T T' : K →L[ℂ] K) (contract : ‖M‖ ≤ 1)
    (factor : ∀ z, M (T' z) = T z)
    (d b : Phys → ℝ) {A : ℝ} (bd : ∀ y, |d y| ≤ A)
    (flat : ∀ y, d y * b y = d y)
    (v dV wV : Lp K 2 μ)
    (hd : ⇑dV =ᵐ[μ] fun y => d y • T (v y))
    (hw : ⇑wV =ᵐ[μ] fun y => b y • T' (v y)) :
    ‖dV‖ ≤ A * ‖wV‖ := by
  have hA : 0 ≤ A := (abs_nonneg _).trans (bd 0)
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hd,hw] with y hyD hyW
  have key : dV y = d y • M (wV y) := by
    rw [hyD,hyW,M.map_smul_of_tower,smul_smul,flat y,factor]
  have hn : ‖M (wV y)‖ ≤ ‖wV y‖ :=
    (M.le_opNorm _).trans ((mul_le_mul_of_nonneg_right contract (norm_nonneg _)).trans_eq (one_mul _))
  rw [key,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul (bd y) hn (norm_nonneg _) hA

/-- The transverse profiles used by the shifted and literal wider pads. -/
abbrev driftRadialPadCut (h₀ : ℝ) (j : ℕ) (y : Phys) : ℝ :=
  ConormalInteriorStep.variableRadialCut ((2*(j:ℝ)+1)*h₀) ((2*(j:ℝ)+2)*h₀) ‖y‖

/-- One derivative constant for the finite pad range. It depends only on the
transverse cutoff profiles at `h₀` and `top`, not on the step, cell, symbols,
energy normalization, or input column. -/
theorem exists_driftRadialPad_partial_bound {h₀ : ℝ} (hh₀ : 0 < h₀) (top : ℕ) :
    ∃ A ≥ (0 : ℝ), ∀ j ≤ top, ∀ (h y : Phys) (i : Fin 3),
      |cutoffPartial (fun z => driftRadialPadCut h₀ j (z - h)) i y| ≤ A := by
  have bounds (j : ℕ) := shift_sup_bounds (radial_pad_smooth hh₀ j).1 (radial_pad_smooth hh₀ j).2
  choose A hA A' hA' bound using bounds
  obtain ⟨B,hB,hAB⟩ := exists_uniform_pad_bound A' hA' top
  exact ⟨B,hB,fun j hj h y i => ((bound j h).2 y i).trans (hAB j hj)⟩

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain LiftRegularity
open private map_scaled from ThermalCrystals.Ground.PhysicalConormalGate

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3 = n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C : ℝ} (Q : Γ.NormingExteriorForm hN gr X Y δ C)
local notation "L" => Λ.supercell l hl
local notation "H" => Lp (ColumnSpace' L n) 2 (volume : Measure Phys)

/-- The derivative of the inner physical gate factors through the literal
wider value. Only the spectator symbol itself factors: there is no spectator
derivative or derivative of the wider cutoff in this estimate. -/
theorem physical_gate_derivative_le_wider_value {α : ℝ} (ha : 0 < α)
    {Y₀ : Set Phys} (mY : MeasurableSet Y₀) {g g' m : Rep n}
    (d : FirstDerivatives L g) (sg : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π) = g q)
    (d' : FirstDerivatives L g') (sg' : ∀ (π : Equiv.Perm (Fin n)) q, g' (q ∘ π) = g' q)
    (factor : ∀ q, m q * g' q = g q) (range : ∀ q, |m q| ≤ 1)
    (a b : Phys → ℝ) (sa : ContDiff ℝ ∞ a) (ca : HasCompactSupport a)
    (sb : ContDiff ℝ ∞ b) (cb : HasCompactSupport b)
    (i : Fin 3) {A : ℝ} (bd : ∀ y, |cutoffPartial a i y| ≤ A)
    (flat : ∀ y, cutoffPartial a i y * b y = cutoffPartial a i y)
    (v : H) :
    ‖(conormalGate Q ha mY d sg a sa ca).derivative i v‖ ≤
      A * ‖(conormalGate Q ha mY d' sg' b sb cb).value v‖ := by
  let D := (conormalGate Q ha mY d sg a sa ca).derivative i
  let W := (conormalGate Q ha mY d' sg' b sb cb).value
  have hd : ⇑(D v) =ᵐ[volume] fun y => cutoffPartial a i y • twoHoleColumnMult L g (v y) :=
    mask_derivative_ae (conormalEvaluation Q α) (conormalEvaluation_injective Q ha) mY
      (conormalSpectatorMap Q d sg) (twoHoleColumnMult L g) (map_scaled Q d sg)
      (isSelfAdjoint_twoHoleColumnMult L g).adjoint_eq a sa ca i v
  have hw : ⇑(W v) =ᵐ[volume] fun y => b y • twoHoleColumnMult L g' (v y) :=
    mask_value_ae (conormalEvaluation Q α) (conormalEvaluation_injective Q ha) mY
      (conormalSpectatorMap Q d' sg') (twoHoleColumnMult L g') (map_scaled Q d' sg')
      (isSelfAdjoint_twoHoleColumnMult L g').adjoint_eq b sb cb v
  exact norm_cutoff_derivative_of_factor (twoHoleColumnMult L m) (twoHoleColumnMult L g)
    (twoHoleColumnMult L g') (norm_twoHoleColumnMult_le_one range)
    (fun v => columnMult_apply_of_symbol_factor factor v) (cutoffPartial a i) b bd flat v _ _ hd hw

/-- The same translated gate used by the reverse-shift drift commutator. -/
abbrev conormalDriftRadialGateShift {α : ℝ} (ha : 0 < α)
    {Y₀ : Set Phys} (mY : MeasurableSet Y₀) {g : Rep n}
    (d : FirstDerivatives L g) (sg : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π) = g q)
    {h₀ : ℝ} (hh₀ : 0 < h₀) (j : ℕ) (h : Phys) :=
  conormalGate Q ha mY d sg (fun y => driftRadialPadCut h₀ j (y - h))
    (contDiff_shift (radial_pad_smooth hh₀ j).1 h)
    (hasCompactSupport_shift (radial_pad_smooth hh₀ j).2 h)

/-- The unshifted physical radial gate, with its actual kinetic value. -/
abbrev conormalDriftRadialGate {α : ℝ} (ha : 0 < α)
    {Y₀ : Set Phys} (mY : MeasurableSet Y₀) {g : Rep n}
    (d : FirstDerivatives L g) (sg : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π) = g q)
    {h₀ : ℝ} (hh₀ : 0 < h₀) (j : ℕ) :=
  conormalGate Q ha mY d sg (driftRadialPadCut h₀ j)
    (radial_pad_smooth hh₀ j).1 (radial_pad_smooth hh₀ j).2

private theorem gate_value_cut_congr {α : ℝ} (ha : 0 < α)
    {Y₀ : Set Phys} (mY : MeasurableSet Y₀) {g : Rep n}
    (d : FirstDerivatives L g) (sg : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π) = g q)
    (a b : Phys → ℝ) (sa : ContDiff ℝ ∞ a) (ca : HasCompactSupport a)
    (sb : ContDiff ℝ ∞ b) (cb : HasCompactSupport b) (same : a = b) (v : H) :
    (conormalGate Q ha mY d sg a sa ca).value v =
      (conormalGate Q ha mY d sg b sb cb).value v := by
  subst b
  rfl

/-- With the reverse step `-h`, the commutator moves the literal inner
mask to the gate with cutoff `aⱼ (· - h)`. The spectator symbol is unchanged. -/
theorem physical_driftRadialGate_move {α : ℝ} (ha : 0 < α)
    {Y₀ : Set Phys} (mY : MeasurableSet Y₀) {g : Rep n}
    (d : FirstDerivatives L g) (sg : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π) = g q)
    {h₀ : ℝ} (hh₀ : 0 < h₀) (j : ℕ) (h : Phys)
    (ξ : Phys → ℂ) (mξ : MemLp ξ ⊤ (volume : Measure Phys)) (i : Fin 3) (v : H) :
    driftComm ξ mξ (-h) i ((conormalDriftRadialGate Q ha mY d sg hh₀ j).value v) =
      (conormalDriftRadialGateShift Q ha mY d sg hh₀ j h).value (driftComm ξ mξ (-h) i v) := by
  let a := driftRadialPadCut h₀ j
  have sa : ContDiff ℝ ∞ a := (radial_pad_smooth hh₀ j).1
  have ca : HasCompactSupport a := (radial_pad_smooth hh₀ j).2
  have sa' : ContDiff ℝ ∞ (fun y => a (y + -h)) := by
    simpa only [← sub_eq_add_neg] using contDiff_shift sa h
  have ca' : HasCompactSupport (fun y => a (y + -h)) := by
    simpa only [← sub_eq_add_neg] using hasCompactSupport_shift ca h
  have move := driftComm_mask_value (conormalEvaluation Q α) (conormalEvaluation_injective Q ha) mY
    (conormalSpectatorMap Q d sg) (twoHoleColumnMult L g) (map_scaled Q d sg)
    (isSelfAdjoint_twoHoleColumnMult L g).adjoint_eq a sa ca ξ mξ (-h) i sa' ca' v
  have same : (fun y => a (y + -h)) = (fun y => a (y - h)) :=
    funext fun y => congrArg a (sub_eq_add_neg y h).symm
  have transport := gate_value_cut_congr Q ha mY d sg _ _ sa' ca'
    (contDiff_shift sa h) (hasCompactSupport_shift ca h) same (driftComm ξ mξ (-h) i v)
  exact move.trans transport

/-- Hide the L² norm elaboration on the two concrete physical masks behind
a typed predicate before supplying the charge and rung parameters. -/
def PhysicalRadialDerivativePad {α : ℝ} (ha : 0 < α)
    {Y₀ : Set Phys} (mY : MeasurableSet Y₀) {g g' : Rep n}
    (d : FirstDerivatives L g) (sg : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π) = g q)
    (d' : FirstDerivatives L g') (sg' : ∀ (π : Equiv.Perm (Fin n)) q, g' (q ∘ π) = g' q)
    {h₀ : ℝ} (hh₀ : 0 < h₀) (j : ℕ) (h : Phys) (A : ℝ) : Prop :=
  ∀ (i : Fin 3) (v : H),
    ‖(conormalDriftRadialGateShift Q ha mY d sg hh₀ j h).derivative i v‖ ≤
      A * ‖(conormalDriftRadialGate Q ha mY d' sg' hh₀ (j+1)).value v‖

private theorem radial_derivative_pad_of_factor {α : ℝ} (ha : 0 < α)
    {Y₀ : Set Phys} (mY : MeasurableSet Y₀) {g g' m : Rep n}
    (d : FirstDerivatives L g) (sg : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π) = g q)
    (d' : FirstDerivatives L g') (sg' : ∀ (π : Equiv.Perm (Fin n)) q, g' (q ∘ π) = g' q)
    (factor : ∀ q, m q * g' q = g q) (range : ∀ q, |m q| ≤ 1)
    {h₀ : ℝ} (hh₀ : 0 < h₀) (j : ℕ) (h : Phys) (hh : ‖h‖ < h₀)
    {A : ℝ} (bd : ∀ y i, |cutoffPartial (fun z => driftRadialPadCut h₀ j (z - h)) i y| ≤ A) :
    PhysicalRadialDerivativePad Q ha mY d sg d' sg' hh₀ j h A := by
  intro i v
  exact physical_gate_derivative_le_wider_value Q ha mY (m := m) d sg d' sg' factor range
    (fun y => driftRadialPadCut h₀ j (y - h)) (driftRadialPadCut h₀ (j+1))
    (contDiff_shift (radial_pad_smooth hh₀ j).1 h)
    (hasCompactSupport_shift (radial_pad_smooth hh₀ j).2 h)
    (radial_pad_smooth hh₀ (j+1)).1 (radial_pad_smooth hh₀ (j+1)).2 i
    (fun y => bd y i) (fun y => (radial_pad_shift_margin hh₀ j h hh).2.2 y i) v

/-- This version fixes the derivative constant outside the cell quantifier. -/
theorem physical_rung_radial_derivative_pad_of_bound {Λ' : Lattice} {M' : NeutralMotif Λ'}
    {l' : ℕ} {hl' : 1 ≤ l'} (Γ' : GroundCell M' l' hl')
    {hN' : M'.q*l'^3 = (M'.q*l'^3-2)+2}
    {gr' : GreenLocalRepresentative (Λ'.supercell l' hl') Γ'.cell.green}
    {X' Y' : Cell} {δ' C' α : ℝ}
    (Q' : Γ'.NormingExteriorForm hN' gr' X' Y' δ' C') (ha : 0 < α)
    {Y₀ : Set Phys} (mY : MeasurableSet Y₀) (ηs : NeutralSmear)
    {ρ : ℝ} (hη : GreenSmear ρ ηs.profile) (c R : Phys)
    (Z ζ r_obs p q δg : ℝ) (hδg : 0 < δg) {h₀ : ℝ} (hh₀ : 0 < h₀) (top : ℕ)
    {A : ℝ} (bound : ∀ j ≤ top, ∀ (h y : Phys) (i : Fin 3),
      |cutoffPartial (fun z => driftRadialPadCut h₀ j (z - h)) i y| ≤ A) :
    ∀ j ≤ top, ∀ (h : Phys), ‖h‖ < h₀ →
      PhysicalRadialDerivativePad Q' ha mY
        (Γ'.twoHoleGateFirst ηs hη c R Z ζ r_obs p (q + (j:ℝ)/2) δg j)
        (Γ'.twoHoleGateRep_perm ηs hη c R Z ζ r_obs p (q + (j:ℝ)/2) δg j)
        (Γ'.twoHoleGateFirst ηs hη c R Z ζ r_obs p (q + ((j+1:ℕ):ℝ)/2) δg (j+1))
        (Γ'.twoHoleGateRep_perm ηs hη c R Z ζ r_obs p (q + ((j+1:ℕ):ℝ)/2) δg (j+1))
        hh₀ j h A := by
  intro j hj h hh
  have factor (z : SectorConfig (M'.q*l'^3-2)) :
      Γ'.twoHoleGateRep ηs hη c R Z ζ r_obs 0 (-1/2) δg j z *
        Γ'.twoHoleGateRep ηs hη c R Z ζ r_obs p (q + ((j+1:ℕ):ℝ)/2) δg (j+1) z =
        Γ'.twoHoleGateRep ηs hη c R Z ζ r_obs p (q + (j:ℝ)/2) δg j z := by
    have hf := Γ'.twoHoleGateRep_factor ηs hη c R Z ζ r_obs p (q + (j:ℝ)/2) δg hδg j z
    have ex : q + (j:ℝ)/2 + 1/2 = q + ((j+1:ℕ):ℝ)/2 := by push_cast; ring
    rw [ex] at hf
    exact hf
  exact radial_derivative_pad_of_factor Q' ha mY
    (m := Γ'.twoHoleGateRep ηs hη c R Z ζ r_obs 0 (-1/2) δg j)
    (Γ'.twoHoleGateFirst ηs hη c R Z ζ r_obs p (q + (j:ℝ)/2) δg j)
    (Γ'.twoHoleGateRep_perm ηs hη c R Z ζ r_obs p (q + (j:ℝ)/2) δg j)
    (Γ'.twoHoleGateFirst ηs hη c R Z ζ r_obs p (q + ((j+1:ℕ):ℝ)/2) δg (j+1))
    (Γ'.twoHoleGateRep_perm ηs hη c R Z ζ r_obs p (q + ((j+1:ℕ):ℝ)/2) δg (j+1))
    factor (Γ'.twoHoleGateRep_factor_abs_le_one ηs hη c R Z ζ r_obs δg j)
    hh₀ j h hh (bound j hj h)

end ThermalCrystals.Ground.GroundCell

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

section wider

variable {F Q H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}

private theorem literal_wider_kinetic_dom (G : AngularChartDomain F Q H n) (J : G.Mask)
    (norming : ∀ f, ‖f‖ ^ 2 = ‖G.spectator f‖ ^ 2 + ∑ i, ‖G.dy i f‖ ^ 2)
    (χ ψ : ℝ → ℝ) (nest : ∀ r, |χ r| ≤ ψ r) (r : ℝ) (f : F) :
    ‖χ r • (J.value.comp G.kinetic) f‖ ^ 2 ≤ ‖G.embed‖ ^ 2 * ‖ψ r • J.full f‖ ^ 2 := by
  let z := J.full f
  have hψ : 0 ≤ ψ r := (abs_nonneg _).trans (nest r)
  have hs : ‖G.spectator z‖ ≤ ‖z‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norming z]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hk : ‖G.kinetic z‖ ≤ ‖G.embed‖ * ‖z‖ :=
    (G.embed.le_opNorm (G.spectator z)).trans
      (mul_le_mul_of_nonneg_left hs (norm_nonneg _))
  have hn : ‖χ r • G.kinetic z‖ ≤ ‖G.embed‖ * ‖ψ r • z‖ := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hψ]
    calc
      _ ≤ ψ r * (‖G.embed‖ * ‖z‖) := mul_le_mul (nest r) hk (norm_nonneg _) hψ
      _ = _ := by ring
  change ‖χ r • J.value (G.kinetic f)‖ ^ 2 ≤ _
  rw [← J.kinetic f]
  simpa only [z,mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hn 2

/-- The actual paid drift mass uses the wider section at the same slot, not
the kernel y-source sum of lower slots. The order-zero source identity
keeps the entire x-word on the root family. -/
theorem physical_driftYc_le_wider_secEnergy (G : AngularChartDomain F Q H n) (J : G.Mask)
    (norming : ∀ f, ‖f‖ ^ 2 = ‖G.spectator f‖ ^ 2 + ∑ i, ‖G.dy i f‖ ^ 2)
    (J₂ : F →L[ℂ] F) (col : List ConormalGenerator → Lp F 2 μ)
    (word : List ConormalGenerator) (χ ψ : ℝ → ℝ)
    (hψ : MemLp (fun x : Phys => ψ ‖x‖) ⊤ μ) (nest : ∀ r, |χ r| ≤ ψ r)
    {Bd : ℝ} (hBd : 0 ≤ Bd)
    (dom : ∀ r f, ‖χ r • J₂ f‖ ^ 2 ≤ Bd * ‖ψ r • J.full f‖ ^ 2)
    {k : ℕ} {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ)
    (ne : (secEnergySet G.fibre k a δ (G.kinetic.compLp (col word)) J.value ψ
      (ConormalChartColumns.slotForm J k a δ ψ (col word))).Nonempty) :
    ConormalChartColumns.driftYc J₂ (J.value.comp G.kinetic) χ a δ k word col ≤
      (Bd + ‖G.embed‖ ^ 2) * secEnergy G.fibre k a δ (G.kinetic.compLp (col word)) J.value ψ
        (ConormalChartColumns.slotForm J k a δ ψ (col word)) := by
  have order := ConormalChartColumns.ySources_order_zero_sum word
    (fun w => ConormalChartColumns.driftMass J₂ (J.value.comp G.kinetic) χ a δ k (col w))
  refine le_trans order.le ?_
  let B := Bd + ‖G.embed‖ ^ 2
  have hB : 0 ≤ B := add_nonneg hBd (sq_nonneg _)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let t := ε / (B + 1)
  have hd : 0 < B + 1 := by linarith
  have ht : 0 < t := div_pos hε hd
  obtain ⟨D,hu,hJ,hχ,hf,hD⟩ := exists_secEnergy_lt ne ht
  have hform : D.formRep =ᵐ[μ] fun x => (angularWeight a δ ‖x‖ * D.χ ‖x‖) •
      J.form (G.spectator (angularTail k (col word) x)) := by
    rw [hχ]
    exact hf
  have hfirst := physical_fullMass_le_wider_section G J norming J₂ (col word) χ ψ hψ hBd
    dom ha hδ D hu hJ hχ hform
  have hsecond := physical_fullMass_le_wider_section G J norming (J.value.comp G.kinetic)
    (col word) χ ψ hψ (sq_nonneg ‖G.embed‖) (literal_wider_kinetic_dom G J norming χ ψ nest)
    ha hδ D hu hJ hχ hform
  have hm : ConormalChartColumns.driftMass J₂ (J.value.comp G.kinetic) χ a δ k (col word) ≤ B * D.energy := by
    unfold ConormalChartColumns.driftMass
    exact (add_le_add hfirst hsecond).trans_eq (add_mul _ _ _).symm
  have hBt : B * t ≤ ε := by
    have cancel : t * (B + 1) = ε := div_mul_cancel₀ ε hd.ne'
    calc
      B * t = t * (B + 1) - t := by ring
      _ = ε - t := by rw [cancel]
      _ ≤ ε := sub_le_self _ ht.le
  refine hm.trans ((mul_le_mul_of_nonneg_left hD.le hB).trans ?_)
  rw [mul_add B]
  exact add_le_add (le_refl _) hBt

end wider

end ThermalCrystals.Ground.ColumnEngine
