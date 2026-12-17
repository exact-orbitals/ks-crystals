import ThermalCrystals.NearbyGroundEnergy
import ThermalCrystals.NearbyGridMass
import ThermalCrystals.Uniqueness.FourierApprox

/-! A physical half-temperature heat state controls the local Fermi–Dirac density. -/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.Nearby
open ThermalCrystals.Uniqueness ThermalCrystals.GridMinimizer

private theorem heat_weight_le_fd {β e B a : ℝ} (hβ : 0 < β) (ha : e ≤ a) (hB : e ≤ B) :
    Real.exp (-(β/2)*(a-e)) ^ 2 ≤ ((1+Real.exp (β*B))/2) * fd β 0 a := by
  have hneg : -(β/2)*(a-e) + -(β/2)*(a-e) ≤ 0 := by nlinarith only [mul_nonneg hβ.le (sub_nonneg.mpr ha)]
  have hsum : -(β/2)*(a-e) + -(β/2)*(a-e) + β*a = β*e := by ring
  rw [fd, sub_zero, sq, ←Real.exp_add]
  have h0 := (Real.exp_le_one_iff).mpr hneg
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hB hβ.le)
  have hden : 0 < 1 + Real.exp (β*a) := by positivity
  rw [show (1+Real.exp (β*B))/2 * (2/(1+Real.exp (β*a))) =
    (1+Real.exp (β*B))/(1+Real.exp (β*a)) by ring]
  apply (le_div_iff₀ hden).mpr
  rw [mul_add,mul_one,←Real.exp_add,hsum]
  linarith

private theorem basis_sum_ae {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (a : ℕ → ℂ) (S : Finset ℕ) :
    ((∑ i ∈ S, a i • hilbertBasis E i : Lp ℂ 2 μcell) : Cell → ℂ) =ᵐ[μcell]
      fun x => ∑ i ∈ S, a i * E.φ i x := by
  have hs := Lp.coeFn_finsetSum S (fun i => a i • hilbertBasis E i)
  have ht : ∀ᵐ x ∂μcell, ∀ i, (a i • hilbertBasis E i : Lp ℂ 2 μcell) x = a i * E.φ i x := by
    apply ae_all_iff.mpr
    intro i
    rw [hilbertBasis_apply]
    filter_upwards [Lp.coeFn_smul (a i) (eigenvector E i),(E.memL2 i).coeFn_toLp] with x hx hφ
    rw [hx]
    change a i * ((E.memL2 i).toLp (E.φ i) x) = _
    rw [hφ]
  filter_upwards [hs,ht] with x hx ht
  rw [hx]
  simp only [Finset.sum_apply,ht]

/-- For any normalized sequence of input coefficients, the physical half-temperature
heat state is bounded pointwise by the original fibre density. The finite approximants
converge along an a.e. subsequence of the Hilbert expansion. -/
theorem heat_fd_density_le {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) {β e B : ℝ} (hβ : 0 < β) (hB : e ≤ B) (hlow : ∀ i, e ≤ E.ε i)
    (c : ℕ → ℂ) (hc : (∑' i, ‖c i‖^2) = 1) (y : Lp ℂ 2 μcell)
    (hy : ∀ i, (hilbertBasis E).repr y i =
      (Real.exp (-(β/2)*(E.ε i-e)) : ℂ) * c i)
    (hs : ∀ᵐ x ∂μcell, Summable fun i => fd β 0 (E.ε i) * ‖E.φ i x‖^2) :
    ∀ᵐ x ∂μcell, ‖y x‖^2 ≤ ((1+Real.exp (β*B))/2) * fibreDensity β 0 E x := by
  let a (i : ℕ) := (hilbertBasis E).repr y i
  let H := (1+Real.exp (β*B))/2
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hcs : Summable (fun i => ‖c i‖^2) := by
    by_contra h
    rw [tsum_eq_zero_of_not_summable h] at hc
    norm_num at hc
  have hbound (x : Cell) (hx : Summable fun i => fd β 0 (E.ε i) * ‖E.φ i x‖^2)
      (S : Finset ℕ) : ‖∑ i ∈ S, a i * E.φ i x‖ ^ 2 ≤ H * fibreDensity β 0 E x := by
    let b (i : ℕ) := Real.exp (-(β/2)*(E.ε i-e)) * ‖E.φ i x‖
    have hab (i : ℕ) : ‖a i * E.φ i x‖ = ‖c i‖*b i := by
      dsimp only [a,b]
      rw [hy,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      ring
    have hb (i : ℕ) : b i ^ 2 ≤ H * (fd β 0 (E.ε i) * ‖E.φ i x‖ ^2) := by
      dsimp only [b]; rw [mul_pow,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (heat_weight_le_fd hβ (hlow i) hB) (sq_nonneg _)
    have ht := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S (fun i => a i * E.φ i x)) 2
    simp_rw [hab] at ht
    calc
      _ ≤ _ := ht.trans (Finset.sum_mul_sq_le_sq_mul_sq S (fun i => ‖c i‖) b)
      _ ≤ ∑ i ∈ S, b i ^ 2 := mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        ((hcs.sum_le_tsum S fun _ _ => sq_nonneg _).trans_eq hc)
      _ ≤ ∑ i ∈ S, H * (fd β 0 (E.ε i) * ‖E.φ i x‖ ^2) := Finset.sum_le_sum fun i _ => hb i
      _ ≤ _ := by
        rw [←Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hx.sum_le_tsum S fun _ _ => mul_nonneg (fd_pos _ _ _).le (sq_nonneg _)) hH
  have hl := ((hilbertBasis E).hasSum_repr y).tendsto_sum_nat
  have hm := tendstoInMeasure_of_tendsto_Lp hl
  have hraw : TendstoInMeasure μcell (fun k x => ∑ i ∈ Finset.range k, a i * E.φ i x)
      atTop (y : Cell → ℂ) :=
    TendstoInMeasure.congr (fun k => basis_sum_ae E a (Finset.range k)) (Filter.EventuallyEq.rfl) hm
  obtain ⟨φ,_,hae⟩ := hraw.exists_seq_tendsto_ae
  filter_upwards [hae,hs] with x hx hsx
  exact le_of_tendsto_of_tendsto' (hx.norm.pow 2) tendsto_const_nhds fun k => hbound x hsx (Finset.range (φ k))

/-- A half-unit essential-uniform error of the transformed heat state gives a
pointwise lower bound for its physical representative. -/
theorem ground_sq_le_four_heat {g : Cell → ℝ} {u y : Cell → ℂ}
    (hy : y =ᵐ[μcell] fun x => (g x : ℂ)*u x)
    (hu : eLpNorm (fun x => u x - 1) ∞ μcell ≤ ENNReal.ofReal (1/2:ℝ)) :
    ∀ᵐ x ∂μcell, g x ^ 2 ≤ 4 * ‖y x‖ ^ 2 := by
  filter_upwards [hy,ae_le_eLpNormEssSup (f := fun x => u x - 1) (μ := μcell)] with x hx he
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((he.trans eLpNormEssSup_le_eLpNorm_top).trans hu)
  change (‖u x-1‖ₑ).toReal ≤ _ at h
  rw [toReal_eNorm,ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1/2:ℝ))] at h
  have hh := norm_le_norm_sub_add (1:ℂ) (u x)
  rw [norm_one,norm_sub_rev] at hh
  have hu2 : 1 ≤ 4*‖u x‖^2 := by nlinarith only [h,hh,sq_nonneg (‖u x‖-1/2)]
  rw [hx,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  nlinarith only [mul_le_mul_of_nonneg_left hu2 (sq_nonneg (g x))]

/-- A fixed momentum ball contributes a mesh-independent proportion of nodes.
If the transformed half-temperature heat state stays within 1/2 of one there,
the original represented density gives a uniform pointwise upper bound on g². -/
theorem ground_sq_le_of_nearby_heat (L : Lattice) {β B r : ℝ} (hβ : 0 < β) (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ C > (0:ℝ), ∀ {G : ℕ}, 0 < G → ∀ {v ρ : Cell → ℝ} (R : GridFDRep L β 0 v ρ G),
      ∀ {i₀ g}, IsCanonicalGridGround R i₀ g → (R.E 0).ε i₀ ≤ B →
      (∀ j : Fin 3 → Fin G, 2*L.kin (gridPoint G j) 0 ≤ r^2 →
        ∃ (y : Lp ℂ 2 μcell) (u : Cell → ℂ),
          (∀ i, (hilbertBasis (R.E (gridPoint G j))).repr y i =
            (Real.exp (-(β/2)*((R.E (gridPoint G j)).ε i-(R.E 0).ε i₀)) : ℂ) *
              inner2 ((R.E (gridPoint G j)).φ i) (fun x => (g x : ℂ))) ∧
          ((y : Cell → ℂ) =ᵐ[μcell] fun x => (g x : ℂ)*u x) ∧
          eLpNorm (fun x => u x - 1) ∞ μcell ≤ ENNReal.ofReal (1/2:ℝ)) →
      ∀ {M : ℝ}, (∀ᵐ x ∂μcell, ρ x ≤ M) → ∀ᵐ x ∂μcell, g x^2 ≤ C * L.vol * M := by
  classical
  obtain ⟨c,hc,hcount⟩ := NearbyGrid.nearby_grid_mass_card L
  let a := c*r^3
  have ha : 0 < a := by dsimp [a]; positivity
  let H := 4*((1+Real.exp (β*B))/2)
  have hH : 0 < H := by dsimp [H]; positivity
  refine ⟨H/a,div_pos hH ha,?_⟩
  intro G hG v ρ R i₀ g hg hB hheat M hM
  let S := Finset.univ.filter (fun j : Fin 3 → Fin G => 2*L.kin (gridPoint G j) 0 ≤ r^2)
  let w := ((G:ℝ)^3)⁻¹
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hcS : a ≤ w*(S.card : ℝ) := hcount G hG r hr hr1
  let F (j : Fin 3 → Fin G) := fibreDensity β 0 (R.E (gridPoint G j))
  have hj : ∀ᵐ x ∂μcell, ∀ j ∈ S, g x^2 ≤ H*F j x := by
    apply ae_all_iff.mpr
    intro j
    by_cases hj : j ∈ S
    · obtain ⟨y,u,hy,hu,hu1⟩ := hheat j (Finset.mem_filter.mp hj).2
      have hfd := heat_fd_density_le (R.E (gridPoint G j)) hβ hB (hg.2.2.2.2.2 j)
        (fun i => inner2 ((R.E (gridPoint G j)).φ i) (fun x => (g x : ℂ)))
        (canonical_ground_overlap_hasSum R hg (gridPoint G j)).tsum_eq y hy (ae_of_all _ (R.summable j))
      filter_upwards [hfd,ground_sq_le_four_heat hu hu1] with x hx hyx
      exact fun _ => hyx.trans (by simpa only [H,F,mul_assoc] using mul_le_mul_of_nonneg_left hx (by norm_num : 0 ≤ (4:ℝ)))
    · exact ae_of_all _ fun _ hh => False.elim (hj hh)
  filter_upwards [hj,R.density,hM] with x hx hρx hMx
  have hs : (S.card:ℝ)*g x^2 ≤ H*∑ j, F j x := by
    calc
      _ = ∑ _j ∈ S, g x^2 := by simp
      _ ≤ ∑ j ∈ S, H*F j x := Finset.sum_le_sum fun j hj => hx j hj
      _ ≤ ∑ j, H*F j x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun j _ _ => mul_nonneg hH.le (tsum_nonneg fun i => mul_nonneg (fd_pos _ _ _).le (sq_nonneg _)))
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hh : a*g x^2 ≤ H*(L.vol*M) := by
    calc
      _ ≤ w*((S.card:ℝ)*g x^2) := by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hcS (sq_nonneg _)
      _ ≤ w*(H*∑ j, F j x) := mul_le_mul_of_nonneg_left hs hw
      _ = H*(L.vol*ρ x) := by rw [hρx]; dsimp only [F,w]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMx (vol_pos L).le) hH.le
  calc
    _ ≤ (H*(L.vol*M))/a := (le_div_iff₀ ha).mpr (by simpa only [mul_comm a] using hh)
    _ = _ := by ring

end ThermalCrystals.Nearby
