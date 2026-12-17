import ThermalCrystals.Ground.BandGain

noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped Topology

namespace ThermalCrystals.Ground.JOrigin
open AxisBootstrap

/-- Every subsequence admits a further limit with a continuous centred
gain after extracting the quadratic factor. -/
def Band {q : ℕ} (L : ℝ) (f : ℕ → Chart q → ℂ) : Prop :=
  ∀ δ : ℕ → ℕ, StrictMono δ → ∃ θ : ℕ → ℕ, StrictMono θ ∧
    ∃ g : Chart q → ℂ, ContinuousOn g (ball 0 L) ∧ CentredGain g ∧
      ∀ᵐ z ∂volume.restrict (ball (0 : Chart q) L),
        Tendsto (fun n => f (δ (θ n)) z) atTop (𝓝 (((‖z.1‖^2 : ℝ) : ℂ) * g z))

variable {q : ℕ} {L : ℝ} {f g : ℕ → Chart q → ℂ}

theorem Band.zero : Band L (fun _ (_ : Chart q) => 0) := by
  intro δ _
  refine ⟨id, strictMono_id, fun _ => 0, continuousOn_const, CentredGain.zero, ?_⟩
  refine Eventually.of_forall fun z => ?_
  rw [mul_zero]
  exact tendsto_const_nhds

theorem Band.congr (hf : Band L f) (h : ∀ n z, f n z = g n z) : Band L g :=
  (show f = g from funext fun n => funext (h n)) ▸ hf

theorem Band.add (hf : Band L f) (hg : Band L g) :
    Band L (fun n z => f n z + g n z) := by
  intro δ hδ
  obtain ⟨θ, hθ, u, hu, gu, lu⟩ := hf δ hδ
  obtain ⟨φ, hφ, v, hv, gv, lv⟩ := hg (δ ∘ θ) (hδ.comp hθ)
  refine ⟨θ ∘ φ, hθ.comp hφ, fun z => u z + v z, hu.add hv, gu.add gv, ?_⟩
  filter_upwards [lu, lv] with z huz hvz
  rw [mul_add]
  exact (huz.comp hφ.tendsto_atTop).add hvz

theorem Band.sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → Chart q → ℂ}
    (hf : ∀ i ∈ s, Band L (f i)) : Band L (fun n z => ∑ i ∈ s, f i n z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Band.zero (q := q) (L := L))
  | insert a s ha ih =>
    have h := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert ha] using h

end ThermalCrystals.Ground.JOrigin
