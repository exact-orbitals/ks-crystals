import ThermalCrystals.DiagonalFormConvergence
import ThermalCrystals.PassageResolventComparison
import ThermalCrystals.PassageFDContinuity
import ThermalCrystals.FDUniformKineticLp
import ThermalCrystals.PassageKinetic

/-! Mesh and quasi-momentum passage on the original FD spectral records,
assuming existence of weak eigenbases only for the limiting potential. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal
namespace ThermalCrystals.Passage
open FDSpectralTail

theorem fixed_fibre_setMass_uniform {L : Lattice} {β μ p W : ℝ}
    (hβ : 0 < β) (hp : 3/2 < p) (hW : 0 ≤ W) {v : Cell → ℝ}
    (hv : eLpNorm v (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal W)
    (E : ∀ κ, Eigenbasis L v κ)
    (hs : ∀ κ ∈ BZ, Summable fun i => fd β μ ((E κ).ε i))
    {s : Set Cell} (hsmeas : MeasurableSet s) :
    UniformContinuousOn (fun κ => ∫ x in s, fibreDensity β μ (E κ) x ∂μcell) BZ := by
  obtain ⟨S, _, hS⟩ := lp_ball_common_shift L hp hW
  let a := kinCoercConst L / 2
  have ha : 0 < a := half_pos (kinCoercConst_pos L)
  have hdom {κ} (hκ : κ ∈ BZ) : ∀ f, MemH1 f → FormDom v f :=
    fun f hf => (hS v hv κ hκ f hf).1
  have hco {κ} (hκ : κ ∈ BZ) : CoerciveShift L v κ a S :=
    fun f hf => (hS v hv κ hκ f hf).2
  have hm : MemLp v (ENNReal.ofReal p) μcell := hv.trans_lt ENNReal.ofReal_lt_top
  let B := 4/a
  have hB : 0 < B := by dsimp [B]; positivity
  let D := kineticLipschitz L
  have hD : 0 ≤ D := by dsimp [D,kineticLipschitz]; positivity
  apply Metric.uniformContinuousOn_iff.mpr
  intro ε hε
  obtain ⟨d, hd, htrace⟩ := fd_traceDistance_lt_of_operator_sub_lt L hβ hp hW μ hε
  obtain ⟨r, hr, hFD⟩ := fdOperator_modulus_of_shiftedResolvent hβ μ S d hd
  refine ⟨r / (D*B+1), by positivity, ?_⟩
  intro κ hκ η hη hdist
  rw [dist_eq_norm, lt_div_iff₀ (by positivity : 0 < D*B+1)] at hdist
  let u := ‖κ-η‖
  have hu : 0 ≤ u := norm_nonneg _
  have hsmall : D*u*B < r := by dsimp [u] at *; linarith only [hdist,hu]
  have hforms (f g : Cell → ℂ) (hf : MemH1 f) (hg : MemH1 g)
      (hfB : cellEnergy f ≤ B) (hgB : cellEnergy g ≤ B) :
      ‖form L v κ f g - form L v η f g‖ ≤ D*u*B := by
    have hk := form_quasimomentum_sub_le L v hκ hη hf hg
    change _ ≤ D*u/2 * (cellEnergy f + cellEnergy g) at hk
    have h := mul_le_mul_of_nonneg_left (add_le_add hfB hgB) (by positivity : 0 ≤ D*u/2)
    linarith only [hk,h]
  have hres := spectralResolvent_sub_le (E κ) (E η) hm.aestronglyMeasurable hm.aestronglyMeasurable
    (hdom hκ) (hdom hη) ha (by positivity : 0 ≤ D*u*B) (hco hκ) (hco hη) hforms
  have hop := hFD (E κ) (E η) (hs κ hκ) (hs η hη) _ _ (hres.trans_lt hsmall)
  have ht := htrace hv hv hκ hη (E κ) (E η) (hs κ hκ) (hs η hη) hop
  have hset := setMass_sub_le_traceDistance (fdMatrix β μ (E κ) (hs κ hκ))
    (fdMatrix β μ (E η) (hs η hη)) hsmeas
  simpa only [Real.dist_eq, fdMatrix_density] using hset.trans_lt ht

/-- FD operator-norm convergence for arbitrary node families, including the whole zone. -/
theorem fdOperator_uniform_of_form_convergence {L : Lattice} {β μ p W : ℝ}
    (hβ : 0 < β) (hp : 3/2 < p) (hW : 0 ≤ W)
    {J : ℕ → Type*} {vs : ℕ → Cell → ℝ} {v : Cell → ℝ}
    {κ : (n : ℕ) → J n → Fin 3 → ℝ}
    (hvs : ∀ n, eLpNorm (vs n) (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal W)
    (hv : eLpNorm v (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal W) (hκ : ∀ n j, κ n j ∈ BZ)
    (E : ∀ n j, Eigenbasis L (vs n) (κ n j)) (F : ∀ n j, Eigenbasis L v (κ n j))
    (hsE : ∀ n j, Summable fun i => fd β μ ((E n j).ε i))
    (hsF : ∀ n j, Summable fun i => fd β μ ((F n j).ε i))
    (hform : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ q f g, MemH1 f → MemH1 g →
      cellEnergy f ≤ 1 → cellEnergy g ≤ 1 →
        ‖form L (vs n) q f g - form L v q f g‖ < ε) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ j,
      ‖(fdMatrix β μ (E n j) (hsE n j)).operator - (fdMatrix β μ (F n j) (hsF n j)).operator‖ < ε := by
  obtain ⟨S,_,hS⟩ := lp_ball_common_shift L hp hW
  let a := kinCoercConst L / 2
  have ha : 0 < a := half_pos (kinCoercConst_pos L)
  let B := 4/a
  have hB : 0 < B := by dsimp [B]; positivity
  have hco {V q} (hV : eLpNorm V (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal W) (hq : q ∈ BZ) :
      CoerciveShift L V q a S := fun f hf => (hS V hV q hq f hf).2
  have hm {V : Cell → ℝ} (hV : eLpNorm V (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal W) :
      AEStronglyMeasurable V μcell :=
    (show MemLp V (ENNReal.ofReal p) μcell from hV.trans_lt ENNReal.ofReal_lt_top).aestronglyMeasurable
  have hdom {V q} (hV : eLpNorm V (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal W) (hq : q ∈ BZ) :
      ∀ f, MemH1 f → FormDom V f := fun f hf => (hS V hV q hq f hf).1
  apply fdOperator_uniform_of_resolvent_uniform hβ μ S E F hsE hsF
    (fun n j => shifted_gap (E n j) ha.le (hco (hvs n) (hκ n j)))
    (fun n j => shifted_gap (F n j) ha.le (hco hv (hκ n j)))
  intro d hd
  let z := (d/2)/B
  have hz : 0 < z := by dsimp [z]; positivity
  filter_upwards [hform z hz] with n hn
  intro j
  have hforms := form_sub_le_on_ball (B := B) hB
    (fun f g hf hg hf1 hg1 => (hn (κ n j) f g hf hg hf1 hg1).le)
  have hres := spectralResolvent_sub_le (E n j) (F n j) (hm (hvs n)) (hm hv)
    (hdom (hvs n) (hκ n j)) (hdom hv (hκ n j)) ha (mul_nonneg hB.le hz.le)
    (hco (hvs n) (hκ n j)) (hco hv (hκ n j)) hforms
  apply hres.trans_lt
  dsimp [z]
  rw [mul_div_cancel₀ _ hB.ne']
  exact half_lt_self hd

theorem node_errors_of_form_convergence {L : Lattice} {β μ p W : ℝ}
    (hβ : 0 < β) (hp : 3/2 < p) (hW : 0 ≤ W)
    {J : ℕ → Type*} [∀ n, Fintype (J n)] {vs : ℕ → Cell → ℝ} {v : Cell → ℝ}
    {κ : (n : ℕ) → J n → Fin 3 → ℝ}
    (hvs : ∀ n, eLpNorm (vs n) (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal W)
    (hv : eLpNorm v (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal W) (hκ : ∀ n j, κ n j ∈ BZ)
    (E : ∀ n j, Eigenbasis L (vs n) (κ n j)) (F : ∀ n j, Eigenbasis L v (κ n j))
    (hsE : ∀ n j, Summable fun i => fd β μ ((E n j).ε i))
    (hsF : ∀ n j, Summable fun i => fd β μ ((F n j).ε i))
    (hform : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ q f g, MemH1 f → MemH1 g →
      cellEnergy f ≤ 1 → cellEnergy g ≤ 1 →
        ‖form L (vs n) q f g - form L v q f g‖ < ε) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ n j,
      (fdMatrix β μ (E n j) (hsE n j)).traceDistance (fdMatrix β μ (F n j) (hsF n j)) ≤ e n := by
  exact fd_node_trace_errors hβ hp hW hvs (fun _ => hv) hκ hκ E F hsE hsF
    (fdOperator_uniform_of_form_convergence hβ hp hW hvs hv hκ E F hsE hsF hform)

/-- The residual is chosen before the weak bases. Every family of weak bases for
that same limit yields the exact Bloch density, with unchanged energy labels and
cell-a.e. orbitals on the zone. -/
theorem inverse_same_witness_of_limit_basis {L : Lattice} {β p C : ℝ} {ρ : Cell → ℝ}
    (hβ : 0 < β) (hp : 3/2 < p) (hρ : R1Target L p ρ) (A : SmoothApprox L p ρ)
    (hgrid : ∀ j, ∀ G : ℕ, 0 < G → ∃ v : Cell → ℝ, Kato L v ∧
      Nonempty (GridFDRep L β 0 v (A.ρs j) G) ∧
      eLpNorm (fun x => v x - A.gs j x / (4*A.ρs j x)) (residExp p) μcell ≤ ENNReal.ofReal C) :
    ∃ b : Cell → ℝ, MemLp b (residExp p) μcell ∧ eLpNorm b (residExp p) μcell ≤ ENNReal.ofReal C ∧
      let v := fun x => A.g x / (4*ρ x) + b x
      Kato L v ∧ MemLp v (ENNReal.ofReal (p0 p)) μcell ∧
        ∀ E : ∀ κ, Eigenbasis L v κ, ∃ B : BlochFDRep L β 0 v ρ, ∀ κ ∈ BZ, ∀ i,
          (B.E κ).ε i = (E κ).ε i ∧ (B.E κ).φ i =ᵐ[μcell] (E κ).φ i := by
  let G := fun n : ℕ => n + 1
  have hG n : 0 < G n := Nat.succ_pos n
  obtain ⟨φ, vs, b, R, hφ, hmesh, _, _, hvs, hb, hbn, hK, hv, hforms⟩ :=
    diagonal_grid_form_convergence hp hρ A G hG (tendsto_add_atTop_nat 1) hgrid
  let v := fun x => A.g x / (4*ρ x) + b x
  let Q := ENNReal.ofReal (4*A.m)⁻¹ * ENNReal.ofReal A.K + ENNReal.ofReal C
  have hQ : Q ≠ ⊤ := by dsimp [Q]; finiteness
  let W := Q.toReal
  have hW : 0 ≤ W := ENNReal.toReal_nonneg
  have hWQ : ENNReal.ofReal W = Q := ENNReal.ofReal_toReal hQ
  have hv' : eLpNorm v (ENNReal.ofReal (p0 p)) μcell ≤ ENNReal.ofReal W := hWQ ▸ hv
  have hvs' j : eLpNorm (vs j) (ENNReal.ofReal (p0 p)) μcell ≤ ENNReal.ofReal W := hWQ ▸ hvs j
  refine ⟨b,hb,hbn,hK,hv.trans_lt (lt_top_iff_ne_top.mpr hQ),?_⟩
  intro E
  have hp' := p0_gt_three_halves hp
  obtain ⟨_,hfk⟩ := fdMatrix_uniform_kinetic_zero_lp L hβ hp' hW 0
  have hs (κ) (hκ : κ ∈ BZ) : Summable (fun i => fd β 0 ((E κ).ε i)) := (hfk hv' hκ (E κ)).choose
  let q (n : ℕ) (j : Fin 3 → Fin (G (φ n))) := gridPoint (G (φ n)) j
  have hq n j : q n j ∈ BZ := gridPoint_mem_BZ (hG _) j
  obtain ⟨e,he,herr⟩ := node_errors_of_form_convergence (μ := 0) hβ hp' hW hvs' hv' hq
    (fun n j => (R n).E (q n j)) (fun n j => E (q n j))
    (fun n j => grid_fd_summable (R n) (A.lap_j (φ n)).1 (hG _) j) (fun n j => hs _ (hq n j)) hforms
  exact blochFDRep_of_grid_traceDistance A hφ.tendsto_atTop (fun n => hG (φ n)) hmesh R E hs
    (fun _ hsmeas => fixed_fibre_setMass_uniform hβ hp' hW hv' E hs hsmeas) he herr

/-- The exact passage node follows from existence of weak bases on the extracted
Kato/Lᵖ potential. Summability, κ-regularity, trace convergence, and identification
of the density follow from the proofs above. -/
theorem nodePassage_of_weak_eigenbasis (L : Lattice) {β p : ℝ} (hβ : 0 < β) (hp : 3/2 < p)
    (hbasis : ∀ (v : Cell → ℝ), Kato L v → MemLp v (ENNReal.ofReal (p0 p)) μcell →
      ∀ κ, Nonempty (Eigenbasis L v κ)) : NodePassage L β p := by
  intro ρ hρ A C hgrid
  obtain ⟨b,_,_,hK,hv,hE⟩ := inverse_same_witness_of_limit_basis hβ hp hρ A hgrid
  obtain ⟨B,_⟩ := hE (fun κ => Classical.choice (hbasis _ hK hv κ))
  exact ⟨_,hK,hv,⟨B⟩⟩

end ThermalCrystals.Passage
