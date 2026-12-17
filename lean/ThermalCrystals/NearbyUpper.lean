import ThermalCrystals.NearbyHeatDensity
import ThermalCrystals.NearbyResolventLevels
import ThermalCrystals.NearbyMaxPrinciple
import ThermalCrystals.NearbyEulerHeat
import ThermalCrystals.NearbySelectedWeight
import ThermalCrystals.NearbyFullGroundForm

/-! A direct passage from unit-resolvent control to the FD density. The
backward Euler resolvents contract the essential sup norm. The resolvent
identity telescopes against the unit resolvent before the strong L² heat
limit is taken. This uses the exact heat multiplier at time β/2. -/
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.GridMinimizer
open ThermalCrystals.Nearby ThermalCrystals.Quotient
local notation "H" => Lp ℂ 2 μcell

/-- Every implicit Euler step on this ground solves the weighted differential
equation. Its input ranges over the entire Hilbert space. -/
def SampledEulerWeak {L : Lattice} {β : ℝ} {v ρ g : Cell → ℝ} {G i₀ : ℕ}
    (R : GridFDRep L β 0 v ρ G) (hu : IsCanonicalGridGround R i₀ g)
    (hg : MemLp (fun x => (g x:ℂ)) ∞ μcell)
    (hi : MemLp (fun x => (g x:ℂ)⁻¹) ∞ μcell) : Prop :=
  ∀ (j : Fin 3 → Fin G) (h : ℝ) (hh : 0 < h), h ≤ 1 → ∀ f : H,
    IsMagneticResolvent L (gridPoint G j) g h f
      (nearbyEulerStep (R.E _) (hu.2.2.2.2.2 j) hg hi h hh.le f)

/-- Uniform pointwise comparison from the same-ground differential resolvent.
The upper bound on the individual weight is used to test its own form. Its
numerical value enters neither the radius nor the output constant. -/
theorem nearby_upper_of_sampled_steps (L : Lattice) {β d W : ℝ}
    (hβ : 0 < β) (hd : 0 < d) (hW : 0 < W) (B : ℝ) :
    ∃ C > (0:ℝ), ∀ {G : ℕ}, 0 < G → ∀ {v ρ g : Cell → ℝ} {i₀ : ℕ}
      (R : GridFDRep L β 0 v ρ G) (hu : IsCanonicalGridGround R i₀ g),
      (R.E 0).ε i₀ ≤ B → (∀ᵐ x ∂μcell, d ≤ g x) →
      eLpNorm (fun x => g x^2) (ENNReal.ofReal (8/5:ℝ)) μcell ≤ ENNReal.ofReal W →
      ∀ {M : ℝ}, (∀ᵐ x ∂μcell, ρ x ≤ M) →
      ∀ (hg : MemLp (fun x => (g x:ℂ)) ∞ μcell) (hi : MemLp (fun x => (g x:ℂ)⁻¹) ∞ μcell),
      SampledEulerWeak R hu hg hi → ∀ᵐ x ∂μcell, g x^2 ≤ C * L.vol * M := by
  let t := β/2
  have ht : 0 < t := half_pos hβ
  let A := 512*Real.sqrt (W^(8/9:ℝ)*gradientSobolevConst L/d^2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let D := (2+t)*A
  have hD : 0 ≤ D := mul_nonneg (by linarith) hA
  let r := (2*(1+D))⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := (inv_le_one₀ (by positivity : 0 < 2*(1+D))).2 (by linarith)
  have hrad : D*r ≤ 1/2 := by
    dsimp only [r]; rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
  obtain ⟨C,hC,hresult⟩ := ground_sq_le_of_nearby_heat L (B:=B) hβ hr hr1
  refine ⟨C,hC,?_⟩
  intro G hG v ρ g i₀ R hu hB hfloor hw M hM hg hi hstep
  apply hresult hG R hu hB _ hM
  intro j hj
  let κ := gridPoint G j
  let E := R.E κ
  let e := (R.E 0).ε i₀
  have hl : ∀ n, e ≤ E.ε n := hu.2.2.2.2.2 j
  have hn : ∀ᵐ x ∂μcell, g x ≠ 0 := hfloor.mono fun _ h => (hd.trans_le h).ne'
  let one : H := (memLp_const (μ:=μcell) (p:=2) (1:ℂ)).toLp (fun _ => 1)
  have hone : (one : Cell → ℂ) =ᵐ[μcell] fun _ => 1 := (memLp_const (1:ℂ)).coeFn_toLp
  let T := nearbyGroundResolvent E e hl g hg hi
  let k := Real.sqrt (2*L.kin κ 0)
  have hU : IsMagneticResolvent L κ g 1 (fun _ => 1) (T one) := by
    have hs := hstep j 1 zero_lt_one le_rfl one
    change IsMagneticResolvent L κ g 1 one (nearbyEulerStep E hl hg hi 1 zero_le_one one) at hs
    rw [nearby_euler_step_one E hl hg hi] at hs
    exact hs.congr_input hone
  have hgb : MemLp (fun x => g x^2) ∞ μcell := by
    have htop := canonicalGround_memLp_top R hG hM hu
    simpa only [pow_two] using htop.fun_mul (r:=∞) htop
  have he₁ := (magnetic_resolvent_one_error L κ hU hgb hu.2.2.1.le
    (sq_pos_of_pos hd) hW.le (hfloor.mono fun _ h => pow_le_pow_left₀ hd.le h 2) hw).1
  have hclose : NearbyBound (T one-one) (A*k) := by
    filter_upwards [he₁,hone,Lp.coeFn_sub (T one) one] with x hx ho hs
    rw [hs,Pi.sub_apply,ho]; exact hx
  have hcontract (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (y : H) (a : ℝ) (hy : NearbyBound y a) :
      NearbyBound (nearbyEulerStep E hl hg hi h hh.le y) a := by
    obtain ⟨z,hz⟩ := hy.exists
    exact magnetic_resolvent_bound (hstep j h hh hh1 y) hh.le hg hn (Lp.memLp y)
      ((norm_nonneg _).trans hz) hy
  have heheat := nearby_heat_close_of_resolvent_close E hl hg hi hn one ht hclose hcontract
  let u := nearbyHeat E hl hg hi t ht.le one
  let y := nearbyPhysicalHeat E hl t ht.le (groundMul (fun x => (g x:ℂ)) hg one)
  have hy := nearby_heat_one_data E hl hg hi hn t ht.le
  refine ⟨y,u,hy.1,hy.2,?_⟩
  have hk : k ≤ r := Real.sqrt_le_iff.mpr ⟨hr.le,hj⟩
  have hmeas : AEStronglyMeasurable (fun x => u x - 1) μcell :=
    (Lp.memLp u).aestronglyMeasurable.sub aestronglyMeasurable_const
  rw [eLpNorm_exponent_top hmeas]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [heheat,hone,Lp.coeFn_sub u one] with x hx ho hs
  change ‖(u-one) x‖ ≤ (2+t)*(A*k) at hx
  rw [hs,Pi.sub_apply,ho] at hx
  apply hx.trans
  calc
    (2+t)*(A*k) = D*k := by dsimp [D]; ring
    _ ≤ D*r := mul_le_mul_of_nonneg_left hk hD
    _ ≤ _ := hrad

/-- The ceiling and floor are chosen before the physical target and mesh and
apply to one normalized canonical Γ representative of its given inverse. -/
def SelectedGroundBox (L : Lattice) (β m M K p : ℝ) (P : (Cell → ℝ) → Prop) : Prop :=
  ∃ d > (0:ℝ), ∃ U > (0:ℝ), ∀ ρ lap : Cell → ℝ, IsLaplacian L ρ lap →
    (∀ x, m ≤ ρ x ∧ ρ x ≤ M) → eLpNorm lap (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal K →
    ∀ {G}, 0 < G → ∀ v, P v → ∀ R : GridFDRep L β 0 v ρ G, ∃ i₀ g,
    IsCanonicalGridGround R i₀ g ∧ (∀ᵐ x ∂μcell, d ≤ g x ∧ g x ≤ U)

/-- A form-domain construction of every sampled Euler step combines with the
proved lower-orbital theorem to yield a genuine uniform two-sided bound. -/
theorem selected_box_of_euler (L : Lattice) {β m M K p : ℝ} (hβ : 0 < β)
    {P : (Cell → ℝ) → Prop} (hstrict : StrictGridGroundEstimates L β m M K p P)
    (hsolve : ∀ {G : ℕ}, 0 < G → ∀ {v ρ : Cell → ℝ}, P v → ∀ R : GridFDRep L β 0 v ρ G,
      (∀ᵐ x ∂μcell, ρ x ≤ M) → ∀ {i₀ g} (hu : IsCanonicalGridGround R i₀ g)
      {d : ℝ}, 0 < d → (∀ᵐ x ∂μcell, d ≤ g x) →
      ∀ (hg : MemLp (fun x => (g x:ℂ)) ∞ μcell) (hi : MemLp (fun x => (g x:ℂ)⁻¹) ∞ μcell),
        SampledEulerWeak R hu hg hi) :
    SelectedGroundBox L β m M K p P := by
  obtain ⟨d,hd,W,hW,_,_,hweight⟩ := selected_ground_weight_of_strict L hβ hstrict
  obtain ⟨_,_,B,_,_,_,_,_,henergy⟩ := hstrict
  obtain ⟨C,hC,hupper⟩ := nearby_upper_of_sampled_steps L hβ hd hW B
  refine ⟨d,hd,Real.sqrt (C*L.vol*M)+1,by positivity,?_⟩
  intro ρ lap hlap hb hK G hG v hv R
  obtain ⟨i₀,g,hu,hfloor,_,hw,_⟩ := hweight ρ lap hlap hb hK hG v hv R
  obtain ⟨i',g',hu',_,he,_⟩ := henergy ρ lap hlap hb hK hG v hv R
  have hB : (R.E 0).ε i₀ ≤ B := (hu.2.2.2.2.1 i').trans ((le_abs_self _).trans he)
  have hM : ∀ᵐ x ∂μcell, ρ x ≤ M := Eventually.of_forall fun x => (hb x).2
  have hg : MemLp (fun x => (g x:ℂ)) ∞ μcell := (canonicalGround_memLp_top R hG hM hu).ofReal
  have hi := memLp_top_inv_of_floor hu.2.2.2.1.1.1 hd hfloor
  have hx := hupper hG R hu hB hfloor hw hM hg hi (hsolve hG hv R hM hu hd hfloor hg hi)
  refine ⟨i₀,g,hu,?_⟩
  filter_upwards [hfloor,hx] with x hlow hsq
  exact ⟨hlow, (Real.le_sqrt_of_sq_le hsq).trans (by linarith)⟩

end ThermalCrystals.GridMinimizer
