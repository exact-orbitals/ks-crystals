import ThermalCrystals.QuotientThermal

/-! Hölder representative of the coefficient g², obtained from the actual thermal
sum and positive physical target rather than assuming regularity of g. -/
open MeasureTheory Filter Set Topology
noncomputable section
namespace ThermalCrystals.QuotientThermal

variable {L : Lattice} {β μ : ℝ} {v ρ : Cell → ℝ} {G : ℕ}
local notation "J" => Fin 3 → Fin G

private theorem continuous_of_bound {F : Cell → ℝ} {K α : ℝ} (hα : 0 < α)
    (h : ∀ x y, |F x-F y| ≤ K * dist x y ^ α) : Continuous F := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht : Continuous (fun y : Cell => K * dist y x ^ α) :=
    continuous_const.mul ((Real.continuous_rpow_const hα.le).comp (continuous_id.dist continuous_const))
  apply squeeze_zero (fun y => dist_nonneg) (fun y => (h y x))
  simpa [Real.zero_rpow hα.ne'] using ht.tendsto x

private theorem quotient_bound {F S : Cell → ℝ} {m M H K α : ℝ} (hm : 0 < m)
    (hS : ∀ x, m ≤ S x) (hM : ∀ x, |F x| ≤ M) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hF : ∀ x y, |F x-F y| ≤ H * dist x y ^ α)
    (hd : ∀ x y, |S x-S y| ≤ K * dist x y ^ α) (x y : Cell) :
    |F x/S x-F y/S y| ≤ (H/m+M*K/m^2)*dist x y^α := by
  have hx := hm.trans_le (hS x)
  have hy := hm.trans_le (hS y)
  let t := dist x y ^ α
  have ht : 0 ≤ t := Real.rpow_nonneg dist_nonneg _
  have hsplit : F x/S x-F y/S y = (F x-F y)/S x + F y*((S y-S x)/(S x*S y)) := by
    field_simp; ring
  have h₁ : |(F x-F y)/S x| ≤ H*t/m := by
    rw [abs_div, abs_of_pos hx]
    exact div_le_div₀ (by positivity) (hF x y) hm (hS x)
  have h₂ : |(S y-S x)/(S x*S y)| ≤ K*t/m^2 := by
    rw [abs_div, abs_of_pos (mul_pos hx hy), abs_sub_comm]
    exact div_le_div₀ (by positivity) (hd x y) (sq_pos_of_pos hm)
      (by simpa only [sq] using mul_le_mul (hS x) (hS y) hm.le hx.le)
  calc
    _ ≤ |(F x-F y)/S x| + |F y*((S y-S x)/(S x*S y))| := by rw [hsplit]; exact abs_add_le ..
    _ ≤ H*t/m + M*(K*t/m^2) := by
      rw [abs_mul]
      exact add_le_add h₁ (mul_le_mul (hM y) h₂ (abs_nonneg _) ((abs_nonneg _).trans (hM y)))
    _ = _ := by dsimp [t]; ring

/-- The recovered coefficient is everywhere Hölder continuous and equals the square
of the given ground representative a.e. The floor uses the margin in the physical
density, the lattice volume and the upper bound of the same g. -/
theorem coefficient_of_quotient_density (R : GridFDRep L β μ v ρ G)
    (g : Cell → ℝ) (χ : J → ℕ → Cell → ℂ)
    {m B M H K α : ℝ} (hm : 0 < m) (hB : 0 < B) (hα : 0 < α)
    (hg : ∀ᵐ x ∂μcell, 0 < g x ∧ g x ≤ B)
    (hχ : ∀ j i, (R.E (gridPoint G j)).φ i =ᵐ[μcell] fun x => (g x : ℂ)*χ j i x)
    (hρ : ∀ x, m ≤ ρ x) (hM : ∀ x, |ρ x| ≤ M) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hρh : ∀ x y, |ρ x-ρ y| ≤ H * dist x y^α)
    (hS : ∀ x y, |quotientDensity R χ x-quotientDensity R χ y| ≤ K * dist x y^α) :
    let s := L.vol*m/B^2
    let a := fun x => L.vol * ρ x / quotientDensity R χ x
    (∀ x, s ≤ quotientDensity R χ x) ∧ a =ᵐ[μcell] (fun x => (g x)^2) ∧
      ∀ x y, |a x-a y| ≤ L.vol*(H/s+M*K/s^2)*dist x y^α := by
  let S := quotientDensity R χ
  let s := L.vol*m/B^2
  have hv := vol_pos L
  have hsp : 0 < s := by dsimp [s]; positivity
  have htrue := quotientDensity_identity R g χ hχ
  have hfloorAE : ∀ᵐ x ∂μcell, s ≤ S x := by
    filter_upwards [htrue,hg] with x hxe hgx
    have hpos : 0 < L.vol*ρ x := mul_pos hv (hm.trans_le (hρ x))
    change (g x)^2 * S x = _ at hxe
    have hSx : 0 ≤ S x := nonneg_of_mul_nonneg_right (hxe.ge.trans' hpos.le) (sq_pos_of_pos hgx.1)
    apply (div_le_iff₀ (sq_pos_of_pos hB)).mpr
    calc
      _ ≤ L.vol*ρ x := mul_le_mul_of_nonneg_left (hρ x) hv.le
      _ = (g x)^2 * S x := hxe.symm
      _ ≤ _ := by simpa [mul_comm] using mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hgx.1.le hgx.2 2) hSx
  have hcont := continuous_of_bound hα hS
  have hclosed : IsClosed {x | s ≤ S x} := isClosed_le continuous_const hcont
  have : μcell.IsOpenPosMeasure := by unfold μcell; infer_instance
  have hfloor (x) : s ≤ S x := by
    have hd := μcell.dense_of_ae hfloorAE
    have hx : x ∈ closure {y | s ≤ S y} := hd.closure_eq ▸ mem_univ x
    rwa [hclosed.closure_eq] at hx
  refine ⟨hfloor,?_,?_⟩
  · filter_upwards [htrue] with x hx
    exact (div_eq_iff (hsp.trans_le (hfloor x)).ne').mpr (by linarith only [hx])
  · intro x y
    have h := quotient_bound hsp hfloor hM hH hK hρh hS x y
    change |L.vol*ρ x/S x - L.vol*ρ y/S y| ≤ _
    rw [mul_div_assoc, mul_div_assoc, ←mul_sub, abs_mul,abs_of_pos hv]
    exact (mul_le_mul_of_nonneg_left h hv.le).trans_eq (by ring)

end ThermalCrystals.QuotientThermal
