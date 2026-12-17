import ThermalCrystals.GoodRadius
import ThermalCrystals.GibbsRadialBoundaryTrial

/-! # Gated clipped widths from the empirical supercell distance list -/
noncomputable section
open MeasureTheory Metric Set Finset
open scoped ENNReal
namespace ThermalCrystals.BlobBudget

/-- A capped list of actual distances admits a set of radii of length at
least 3r/4 on which every inside sublist has the required clipped Fourier
window budget. Repeated distances remain distinct labelled particles. -/
theorem clipped_good_radii_of_distances {M : ℕ} (d : Fin M → ℝ) {r K A : ℝ}
    (hr : 0<r) (hK : 4≤K) (hA : 1≤A) (cap : (M:ℝ) ≤ 3*A*K) (D W : ℝ) (hW : 2≤W) :
    ∃ E ⊆ Icc (D*r) ((D+1)*r), MeasurableSet E ∧ ENNReal.ofReal (3/4*r) ≤ volume E ∧
      ∀ R ∈ E, ∀ {n : ℕ} (e : Fin n ↪ Fin M), (∀ i, d (e i) ≤ R) →
        GatedRadii (fun i => min ((R-d (e i))/2) (W*r)) r K (3*A) (384*A) (1/(384*A)) := by
  classical
  have hA' : 0<A := by linarith
  have hK' : 0<K := by linarith
  let μ := ∑ i, Measure.dirac (d i)
  have atoms (R h : ℝ) : μ (closedBall R h) =
      ((univ.filter fun i => d i ∈ closedBall R h).card : ℝ≥0∞) := by
    simp [μ,sum_apply,Measure.dirac_apply' _ measurableSet_closedBall,Set.indicator,Finset.sum_boole]
  have mass : μ univ ≤ ENNReal.ofReal (3*A*K) := by
    simpa [μ,sum_apply] using (ENNReal.ofReal_le_ofReal cap)
  obtain ⟨E,sub,meas,vol,good⟩ := good_radii_measure μ (D:=D) hr hA' hK' mass
  refine ⟨E,sub,meas,vol,?_⟩
  intro R hR n e inside
  let c := 1/(384*A)
  have cp : 0<c := by dsimp [c]; positivity
  have gap := good_radius_empty_strip d (κ:=1) (B:=384*A) hr hK' zero_lt_one
    (by positivity) (by
      rw [div_lt_one (by positivity : 0<384*A)]
      nlinarith) (good R hR)
  apply GatedRadii.clip _ hW
  refine ⟨hr,hK,by positivity,by positivity,cp,(div_le_one (by positivity)).2 (by linarith),
    (by exact (Nat.cast_le.mpr (by simpa using Fintype.card_le_of_injective e e.injective)).trans cap),?_,?_⟩
  · intro i
    have g := gap (e i)
    rw [mem_closedBall,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (inside i))] at g
    have hg : 2 * c/K*r ≤ R-d (e i) := by
      have he : 2*c/K*r=2*1*r/(384*A*K) := by dsimp [c]; ring
      rw [he]; linarith
    apply (le_div_iff₀ hr).2
    change c/K*r ≤ (R-d (e i))/2
    linarith only [hg,show 2*c/K*r=2*(c/K*r) by ring]
  · intro j _
    let s := (c/K)*2^j
    have hs : 0<s := by dsimp [s]; positivity
    let shell := univ.filter fun i => s ≤ ((R-d (e i))/2)/r ∧ ((R-d (e i))/2)/r < c/K*2^(j+1)
    let band := univ.filter fun i => d i ∈ closedBall R (4*s*r)
    have inc : shell.map e ⊆ band := by
      intro k hk
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hk
      have up := (mem_filter.mp hi).2.2
      have top : c/K*2^(j+1)=2*s := by dsimp [s]; rw [pow_succ]; ring
      rw [top] at up
      have close := (div_lt_iff₀ hr).mp up
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rw [mem_closedBall,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (inside i))]
      linarith
    have card : shell.card ≤ band.card := by simpa only [card_map] using Finset.card_le_card inc
    have hg := good R hR (4*s*r) (by positivity)
    rw [atoms] at hg
    have hb : (band.card:ℝ) ≤ 96*A*K*(4*s*r)/r := by
      have re := ENNReal.toReal_mono ENNReal.ofReal_ne_top hg
      simpa [band,ENNReal.toReal_ofReal (by positivity : 0 ≤ 96*A*K*(4*s*r)/r)] using re
    calc
      (shell.card:ℝ) ≤ (band.card:ℝ) := Nat.cast_le.mpr card
      _ ≤ _ := hb.trans_eq (by
        change 96*A*K*(4*s*r)/r = 384*A*K*s
        field_simp
        ring)

end ThermalCrystals.BlobBudget
