import ThermalCrystals.Ground.ShortWeak
import ThermalCrystals.Ground.ShortRadial
import ThermalCrystals.Ground.ShortGainAE
import ThermalCrystals.Ground.ShortMass
import ThermalCrystals.Ground.ShortImageInt

/-! Split the image equation before projecting. Only the scalar frozen form
is extracted in the mixed space. The displacement uses the existing physical
mass bound and its centred receiver difference on the same sequence. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped Topology Asymptotics ENNReal
namespace ThermalCrystals.Ground.JOrigin
open AxisBootstrap

variable {d : ℕ} {L : ℝ}

/-- Tested scalar estimate after removing the radial gauge. -/
def TestedForm (L : ℝ) (f : ℕ → Chart d → ℂ) : Prop :=
  ∃ (κ τ B : ℝ) (v : ℕ → MixedSobolev.Row d),
    (∀ n, ‖v n‖ ≤ B) ∧
    (∀ n, f n =ᵐ[volume.restrict (ball 0 L)] fun z =>
      formGauge κ τ z * MixedSobolev.representative (v n) z) ∧
    Tendsto (fun n => ∫⁻ y in ball (0 : Phys) L,
      ‖MixedSobolev.representative (v n) (0,y)‖ₑ ^ 2) atTop (𝓝 0)

private theorem split_bounds {p q : ℕ → Chart d → ℂ} {a : Chart d → ℂ}
    {B : ℝ} {D : ℝ≥0∞} (hL : 0 < L) (hD : D ≠ ⊤)
    (ct : ∀ n, ContinuousOn (p n) (ball 0 L))
    (bd : ∀ n, ∀ z ∈ ball (0 : Chart d) L, ‖p n z‖ ≤ B)
    (lim : ∀ z ∈ ball (0 : Chart d) L, Tendsto (fun n => p n z) atTop (𝓝 (a z)))
    (small : chartPi1 a =o[𝓝 0] fun z => radius z ^ (2:ℝ))
    (mass : ∀ n, AEStronglyMeasurable (q n) (volume.restrict (ball 0 L)) ∧
      (∫⁻ z in ball (0 : Chart d) L, ‖q n z‖ₑ ^ 2) ≤ D)
    (diff : ReceiverDifference L q) :
    DipoleBounds L (fun n => chartPi1 (fun z => p n z - q n z)) := by
  refine ⟨projected_L2 (p := p) (q := q) hD ct bd mass,?_⟩
  have hi (n) := integrableOn_of_mass hD (mass n)
  obtain ⟨ok,full,cap⟩ := displacement_cap_ae hL hi diff
  have add (n) : chartPi1 (fun z => p n z - q n z) =ᵐ[volume.restrict (ball 0 L)]
      fun z => chartPi1 (p n) z - chartPi1 (q n) z := by
    simpa only [Pi.neg_def,chartPi1_neg,sub_eq_add_neg] using pi_add_ae (ct n) (hi n).neg
  refine ⟨fun z => ok z ∧ ∀ n, chartPi1 (fun x => p n x - q n x) z =
    chartPi1 (p n) z - chartPi1 (q n) z,full.and (ae_all_iff.mpr add),?_⟩
  intro ε hε
  filter_upwards [transfer_cap hL ct bd lim small _ (half_pos hε),cap _ (half_pos hε)] with z hp hq
  rintro ⟨hz,eq⟩ δ hδ
  filter_upwards [hp _ (half_pos hδ),hq hz _ (half_pos hδ)] with n h₁ h₂
  rw [eq n]
  exact (norm_sub_le _ _).trans (by linarith)

/-- Use the physical mass on the image test itself. A single further selection
for the form preserves all pointwise limits of the original row. -/
theorem projected_parts {Z ζ : ℝ} {C : ℂ} {r : Row d L} {θ : ℕ → ℕ}
    {a : Chart d → ℂ} {f q : ℕ → Chart d → ℂ} {D : ℝ≥0∞}
    (hW : theoremJ_pi1_weakPoisson_statement) (hI : theoremJ_pi1_locallyIntegrable_statement)
    (hL : 0 < L) (ha : r.Limit θ a) (mono : StrictMono θ)
    (eq : ∀ n, let g := fun z => C * r.u (θ n) z - (f n z + q n z)
      WeakPoissonOn (ball 0 L) (r.u (θ n)) (physicalSource Z ζ (r.u (θ n)) g 0) ∧
      IntegrableOn g (ball 0 L))
    (hD : D ≠ ⊤)
    (mass : ∀ n, AEStronglyMeasurable (q n) (volume.restrict (ball 0 L)) ∧
      (∫⁻ z in ball (0 : Chart d) L, ‖q n z‖ₑ ^ 2) ≤ D)
    (rad : ∀ n, TagRadialOn (f n) (ball 0 L))
    (form : TestedForm L f) (diff : ReceiverDifference L q) :
    ∃ g : Chart d → ℂ, LocallyIntegrableOn g (ball 0 L) ∧
      (g =o[𝓝 0] fun z => radius z ^ (2:ℝ)) ∧
      WeakPoissonOn (ball 0 L) (chartPi1 a) (physicalSource Z ζ (chartPi1 a) g 0) := by
  obtain ⟨κ,τ,B,u,hu,raw,low⟩ := form
  choose v hnorm even read fixed using fun n => even_representative (rad n) (raw n)
  have hv (n) := (hnorm n).trans (hu n)
  have axis : Tendsto (fun n => ∫⁻ y in ball (0 : Phys) L,
      ‖MixedSobolev.representative (v n) (0,y)‖ₑ ^ 2) atTop (𝓝 0) := by
    simp only [fixed]
    exact low
  let G := fun z : Chart d => formGauge κ τ z
  let F := fun n z => G z * MixedSobolev.representative (v n) z
  obtain ⟨⟨K,_,bound⟩,ct,σ,hσ,b,hb,point,gain⟩ :=
    ShortForm.extract hL F G (by unfold G formGauge; fun_prop)
      (formGauge_modulus κ τ) (fun y => by simp [G,formGauge]) v hv even (fun _ _ _ => rfl)
      axis
  let p := fun n z => C * r.u (θ (σ n)) z - F (σ n) z
  let P := fun z => C * a z - b z
  have via : r.Limit (fun n => θ (σ n)) a :=
    ⟨fun z hz => (ha.point z hz).comp hσ.tendsto_atTop,ha.cont⟩
  have finite (n : ℕ) := CFinalGDRetained.regular_congr
    (g := fun z => p n z - q (σ n) z) (eq (σ n)) (by
      filter_upwards [read (σ n)] with z hz
      rw [sub_add_eq_sub_sub,hz])
  have cont : ContinuousOn P (ball 0 L) :=
    (continuousOn_const.mul (ha.cont.mono ball_subset_closedBall)).sub hb
  have centred : CentredGain P := by
    have h := (ha.scalar hL mono).gain
    refine ⟨(h.small.const_mul_left C).sub gain.small,?_⟩
    refine ((h.holder.const_mul_left C).sub gain.holder).congr'
      (Eventually.of_forall fun z => ?_) EventuallyEq.rfl
    dsimp only [P]
    ring
  refine projected_weak hW hI hL via (fun n => (finite n).1)
    (fun n => (finite n).2.locallyIntegrableOn) ?_
  refine split_bounds (p := p) (q := fun n => q (σ n)) (B := ‖C‖ * r.B + K)
    hL hD ?_ ?_ ?_ (theoremJ_pi1_centred hL cont centred) (fun n => mass (σ n)) ?_
  · exact fun n => (continuousOn_const.mul
      ((r.equi.continuousOn _).mono ball_subset_closedBall)).sub (ct (σ n))
  · intro n z hz
    exact (norm_sub_le _ _).trans (add_le_add ((norm_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left (r.bound _ z (ball_subset_closedBall hz)) (norm_nonneg _)))
      (bound _ z hz))
  · exact fun z hz => ((via.point z (ball_subset_closedBall hz)).const_mul C).sub (point z hz)
  · obtain ⟨ok,full,h⟩ := diff
    refine ⟨ok,full,fun ε hε => ?_⟩
    filter_upwards [h ε hε] with z hz
    exact fun ho δ hδ => hσ.tendsto_atTop.eventually (hz ho δ hδ)

end ThermalCrystals.Ground.JOrigin
