import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroAdjoint
import ThermalCrystals.Ground.LiftPuncturedTests

/-! # Remove both punctures on the first-order product equation -/

noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology ContDiff

namespace ThermalCrystals.Ground.TopZero
open LiftRegularity

open private radial_slot_mem from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroForcing

variable {n m : ℕ}

private theorem pair_left_clm (b : Space m → ℝ) (hb : Continuous b)
    (cb : HasCompactSupport b) {u : Space n × Space m → ℂ} (hu : MemLp u 2 volume) :
    ∃ L : Column n ℝ →L[ℝ] ℂ, ∀ a : Space n → ℝ, Continuous a → HasCompactSupport a →
      pair a b u = L (jetColumn a) := by
  have mb : MemLp b 2 volume := hb.memLp_of_hasCompactSupport cb
  let B := probe (H := ℂ) mb
  let v := fun x => B (mixedSlice u x)
  have mv : MemLp v 2 volume := B.comp_memLp' (memLp_mixedSlice hu)
  let T := (lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).lpPairing (volume : Measure (Space n)) 2 2
  refine ⟨T.flip (mv.toLp v), ?_⟩
  intro a ha ca
  have ma : MemLp a 2 volume := ha.memLp_of_hasCompactSupport ca
  have hi := pair_integrable ha ca hb cb hu
  change Integrable _ ((volume : Measure (Space n)).prod (volume : Measure (Space m))) at hi
  change (∫ z : Space n × Space m, (a z.1 * b z.2) • u z
    ∂(volume : Measure (Space n)).prod (volume : Measure (Space m))) = T (jetColumn a) (mv.toLp v)
  rw [integral_prod _ hi, show jetColumn a = ma.toLp a by simp [jetColumn, ma]]
  change _ = probe ma (mv.toLp v)
  rw [probe_apply]
  apply integral_congr_ae
  filter_upwards [mv.coeFn_toLp, ae_memLp_mixedSlice hu] with x hx hs
  change (mv.toLp v) x = v x at hx
  rw [hx]
  change _ = a x • probe mb (mixedSlice u x)
  rw [probe_apply, ← integral_smul]
  apply integral_congr_ae
  filter_upwards [coeFn_mixedSlice hs] with y hy
  rw [hy, smul_smul]

private theorem pair_left {a : Space n → ℝ} {b : Space m → ℝ}
    (ha : Continuous a) (ca : HasCompactSupport a)
    (hb : Continuous b) (cb : HasCompactSupport b)
    {s : ℕ → Space n → ℝ} (hs : ∀ k, Continuous (s k)) (cs : ∀ k, HasCompactSupport (s k))
    (lim : Tendsto (fun k => jetColumn (s k)) atTop (𝓝 (jetColumn a)))
    {u : Space n × Space m → ℂ} (hu : MemLp u 2 volume) :
    Tendsto (fun k => pair (s k) b u) atTop (𝓝 (pair a b u)) := by
  obtain ⟨L, read⟩ := pair_left_clm b hb cb hu
  rw [read a ha ca]
  exact ((L.continuous.tendsto _).comp lim).congr (fun k => (read _ (hs k) (cs k)).symm)

private theorem pair_right {a : Space n → ℝ} {b : Space m → ℝ}
    (ha : Continuous a) (ca : HasCompactSupport a)
    (hb : Continuous b) (cb : HasCompactSupport b)
    {s : ℕ → Space m → ℝ} (hs : ∀ k, Continuous (s k)) (cs : ∀ k, HasCompactSupport (s k))
    (lim : Tendsto (fun k => jetColumn (s k)) atTop (𝓝 (jetColumn b)))
    {u : Space n × Space m → ℂ} (hu : MemLp u 2 volume) :
    Tendsto (fun k => pair a (s k) u) atTop (𝓝 (pair a b u)) := by
  have h := pair_left hb cb ha ca hs cs lim (swap_mem hu)
  rw [← pair_swap a b u]
  exact h.congr fun k => pair_swap a (s k) u

private theorem kinetic_left (κ : ℝ) {a : Space n → ℝ} {b : Space m → ℝ}
    (ha : ContDiff ℝ ∞ a) (ca : HasCompactSupport a)
    (hb : Continuous b) (cb : HasCompactSupport b)
    (s : ℕ → Cutoff n)
    (lim : Tendsto (fun k => jetColumn (⇑(s k))) atTop (𝓝 (jetColumn a)))
    (der : ∀ v : Space n, Tendsto (fun k => jetColumn (fun x => fderiv ℝ (⇑(s k)) x v))
      atTop (𝓝 (jetColumn (fun x => fderiv ℝ a x v))))
    {u : Space n × Space m → ℂ} {du : Fin n → Space n × Space m → ℂ}
    (hu : MemLp u 2 volume) (hd : ∀ i, MemLp (du i) 2 volume) :
    Tendsto (fun k => kinetic κ (s k) b u du) atTop (𝓝 (kinetic κ a b u du)) := by
  have val {f : Space n × Space m → ℂ} (hf : MemLp f 2 volume) :=
    pair_left ha.continuous ca hb cb (s := fun k => ⇑(s k))
      (fun k => (s k).continuous) (fun k => (s k).hasCompactSupport) lim hf
  unfold kinetic
  refine Tendsto.sub ?_ ((val hu).const_smul (κ ^ 2 / 2))
  apply Tendsto.add
  · apply Tendsto.const_smul
    refine tendsto_finsetSum _ fun i _ => ?_
    exact pair_left (twoHoleTheoremM_part_smooth i ha).continuous (ca.fderiv_apply ℝ _)
      hb cb (s := fun k => twoHoleTheoremM_part i (s k))
      (fun k => (twoHoleTheoremM_part_smooth i (s k).contDiff).continuous)
      (fun k => (s k).hasCompactSupport.fderiv_apply ℝ _)
      (der (EuclideanSpace.single i 1)) (hd i)
  · exact tendsto_finsetSum _ fun i _ => val (radial_slot_mem measurable_fst (hd i) κ i)

private theorem kinetic_right (κ : ℝ) {a : Space n → ℝ} {b : Space m → ℝ}
    (ha : ContDiff ℝ ∞ a) (ca : HasCompactSupport a)
    (hb : Continuous b) (cb : HasCompactSupport b)
    (s : ℕ → Cutoff m)
    (lim : Tendsto (fun k => jetColumn (⇑(s k))) atTop (𝓝 (jetColumn b)))
    {u : Space n × Space m → ℂ} {du : Fin n → Space n × Space m → ℂ}
    (hu : MemLp u 2 volume) (hd : ∀ i, MemLp (du i) 2 volume) :
    Tendsto (fun k => kinetic κ a (s k) u du) atTop (𝓝 (kinetic κ a b u du)) := by
  have val {f : Space n × Space m → ℂ} (hf : MemLp f 2 volume) :=
    pair_right ha.continuous ca hb cb (s := fun k => ⇑(s k))
      (fun k => (s k).continuous) (fun k => (s k).hasCompactSupport) lim hf
  unfold kinetic
  refine Tendsto.sub ?_ ((val hu).const_smul (κ ^ 2 / 2))
  apply Tendsto.add
  · apply Tendsto.const_smul
    exact tendsto_finsetSum _ fun i _ =>
      pair_right (twoHoleTheoremM_part_smooth i ha).continuous (ca.fderiv_apply ℝ _)
        hb cb (s := fun k => ⇑(s k)) (fun k => (s k).continuous)
        (fun k => (s k).hasCompactSupport) lim (hd i)
  · exact tendsto_finsetSum _ fun i _ => val (radial_slot_mem measurable_fst (hd i) κ i)

/-- A first-order law for separated tests avoiding both axes extends to
all compact products in the same chart. The two limits use just L² of
the form observation, the once-tested source and the first kinetic jet. -/
theorem energy_unpunctured (hn : 2 < n) (κ ζ : ℝ) (O : Set (Space n × Phys))
    {u q g : Space n × Phys → ℂ} {dx : Fin n → Space n × Phys → ℂ}
    {dy : Fin 3 → Space n × Phys → ℂ}
    (hu : MemLp u 2 volume) (hx : ∀ i, MemLp (dx i) 2 volume)
    (hy : ∀ j, MemLp (dy j) 2 volume) (hq : MemLp q 2 volume) (hg : MemLp g 2 volume)
    (law : ∀ (a : Space n → ℝ) (b : Phys → ℝ),
      ContDiff ℝ ∞ a → HasCompactSupport a → 0 ∉ tsupport a →
      ContDiff ℝ ∞ b → HasCompactSupport b → 0 ∉ tsupport b →
      tsupport a ×ˢ tsupport b ⊆ O → energy κ ζ a b u dx dy q = pair a b g)
    {a : Space n → ℝ} {b : Phys → ℝ}
    (ha : ContDiff ℝ ∞ a) (ca : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (cb : HasCompactSupport b)
    (inside : tsupport a ×ˢ tsupport b ⊆ O) :
    energy κ ζ a b u dx dy q = pair a b g := by
  obtain ⟨s, supp, _, sv, sd⟩ := punctured_test_approximation hn a ha ca
  have xfull (c : Phys → ℝ) (hc : ContDiff ℝ ∞ c) (cc : HasCompactSupport c)
      (away : 0 ∉ tsupport c) (sub : tsupport c ⊆ tsupport b) :
      energy κ ζ a c u dx dy q = pair a c g := by
    have x := kinetic_left κ ha ca hc.continuous cc s sv sd hu hx
    have y := kinetic_right ζ hc cc ha.continuous ca s sv (swap_mem hu)
      (du := fun j z => dy j z.swap) (fun j => swap_mem (hy j))
    have val {f : Space n × Phys → ℂ} (hf : MemLp f 2 volume) :=
      pair_left ha.continuous ca hc.continuous cc (s := fun k => ⇑(s k))
        (fun k => (s k).continuous) (fun k => (s k).hasCompactSupport) sv hf
    exact tendsto_nhds_unique_of_eventuallyEq ((x.add y).add (val hq)) (val hg)
      (Eventually.of_forall fun k => law (s k) c (s k).contDiff (s k).hasCompactSupport (supp k).2
        hc cc away (fun _ h => inside ⟨(supp k).1 h.1, sub h.2⟩))
  obtain ⟨t, small, _, tv, td⟩ := punctured_test_approximation (by decide : 2 < 3) b hb cb
  have x := kinetic_right κ ha ca hb.continuous cb t tv hu hx
  have y := kinetic_left ζ hb cb ha.continuous ca t tv td (swap_mem hu)
    (du := fun j z => dy j z.swap) (fun j => swap_mem (hy j))
  have val {f : Space n × Phys → ℂ} (hf : MemLp f 2 volume) :=
    pair_right ha.continuous ca hb.continuous cb (s := fun k => ⇑(t k))
      (fun k => (t k).continuous) (fun k => (t k).hasCompactSupport) tv hf
  exact tendsto_nhds_unique_of_eventuallyEq ((x.add y).add (val hq)) (val hg)
    (Eventually.of_forall fun k => xfull (t k) (t k).contDiff (t k).hasCompactSupport
      (small k).2 (small k).1)

end ThermalCrystals.Ground.TopZero
