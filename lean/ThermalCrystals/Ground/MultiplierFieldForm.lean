module

public import ThermalCrystals.Ground.MultiplierFieldJets
public import ThermalCrystals.Ground.TwoHoleFormChart

/-! # Uniform mixed shifted-form bound for the two restored spectator fields -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ComplexConjugate InnerProductSpace
namespace ThermalCrystals.Ground
open Interacting Spectator
namespace SpectatorSymbol

private theorem remove_scalar {S : Lattice} {n : ℕ} (u v : ColumnSpace' S n)
    (F V : TwoColumnIndex n → ℝ) (p : ℝ) (q : ℝ)
    (ae : ∀ᵐ z ∂twoTagColumnMeasure S n, u z≠0 → F z=V z-p)
    (mem : Integrable (fun z => (V z:ℂ)*(conj (u z)*v z)) (twoTagColumnMeasure S n))
    (le : ‖∫ z, (V z:ℂ)*(conj (u z)*v z) ∂twoTagColumnMeasure S n‖ ≤ q) :
    Integrable (fun z => (F z:ℂ)*(conj (u z)*v z)) (twoTagColumnMeasure S n) ∧
    ‖∫ z, (F z:ℂ)*(conj (u z)*v z) ∂twoTagColumnMeasure S n‖ ≤ q+‖p‖*(‖u‖*‖v‖) := by
  let d := twoTagColumnMeasure S n
  let base (z : TwoColumnIndex n) := conj (u z)*v z
  have hb : Integrable base d := by
    simpa only [base,RCLike.inner_apply'] using L2.integrable_inner (𝕜:=ℂ) u v
  have read : (∫ z, base z ∂d) = inner ℂ u v := by
    rw [L2.inner_def]; simp only [base,d,RCLike.inner_apply']
  have eq : (fun z => (F z:ℂ)*base z) =ᵐ[d] fun z => (V z:ℂ)*base z-(p:ℂ)*base z := by
    filter_upwards [ae] with z hz
    by_cases hu : u z=0
    · simp [base,hu]
    · rw [hz hu,Complex.ofReal_sub,sub_mul]
  refine ⟨(mem.sub (hb.const_mul (p:ℂ))).congr eq.symm,?_⟩
  change ‖∫ z, (F z:ℂ)*base z ∂d‖ ≤ _
  rw [integral_congr_ae eq,integral_sub mem (hb.const_mul (p:ℂ)),integral_const_mul,read]
  exact (norm_sub_le ..).trans (add_le_add le (by
    rw [norm_mul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (norm_inner_le_norm u v) (norm_nonneg _)))

private theorem sqrt_cross {u v x y D : ℝ} (hD : 0≤D)
    (h₁ : u≤D*x) (h₂ : v≤D*y) :
    Real.sqrt u*Real.sqrt v ≤ D*(Real.sqrt x*Real.sqrt y) := by
  calc _ ≤ Real.sqrt (D*x)*Real.sqrt (D*y) := mul_le_mul (Real.sqrt_le_sqrt h₁) (Real.sqrt_le_sqrt h₂)
         (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
       _ = D*(Real.sqrt x*Real.sqrt y) := by
         rw [Real.sqrt_mul hD,Real.sqrt_mul hD]
         nlinarith only [congrArg (·*(Real.sqrt x*Real.sqrt y)) (Real.sq_sqrt hD)]

/-- At either observation site, the smeared field component has a uniform
mixed-form bound on the two-hole exterior. The comparison point in the shifted
form is independent of the observation point and both matrix vectors are arbitrary. -/
theorem field_form {Λ : Lattice} (M : NeutralMotif Λ) {c R : Phys} (hne : c≠R) :
    ∃ δ₀>(0:ℝ), ∀ δ, 0<δ → δ≤δ₀ → ∃ a>(0:ℝ), ∃ σ ≥ (0:ℝ), ∃ K ≥ (0:ℝ), ∃ L : ℕ,
    ∀ l (hl : 1≤l), L≤l → ∀ (Γ : GroundCell M l hl) {n : ℕ} (hn : M.q*l^3=n+2)
      (g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green) (η : NeutralSmear) {r : ℝ},
    GreenSmear r η.profile → r≤a →
    let S := Λ.supercell l hl
    let X := greenProjection S c
    let Y := greenProjection S R
    let Q := fun (u : ColumnSpace' S n) (w : Phys × Phys) => Γ.twoHoleRegularForm hn g X Y
      (twoHoleSiteCharge M l hl X) (twoHoleSiteCharge M l hl Y) w.1 w.2 u+σ*‖u‖^2
    (∀ u : ColumnSpace' S n, TwoHoleFormDomain X Y (δ/(l:ℝ)) u → ∀ w : Phys × Phys, ‖w‖≤a → ‖u‖^2 ≤ Q u w) ∧
    ∀ (u v : ColumnSpace' S n), TwoHoleFormDomain X Y (δ/(l:ℝ)) u → TwoHoleFormDomain X Y (δ/(l:ℝ)) v →
    ∀ (x y : Phys), ‖x‖<a → ‖y‖<a → ∀ w : Phys × Phys, ‖w‖≤a → ∀ k : Fin 3,
    let entry := fun (o ξ : Phys) (p : TwoColumnIndex n) =>
      ((restoredVector M l hl Γ.cell.green η o p.2.2.2 ξ k:ℝ):ℂ)*(conj (u p)*v p)
    let N := Real.sqrt (Q u w)*Real.sqrt (Q v w)
    (Integrable (entry c x) (twoTagColumnMeasure S n) ∧ ‖∫ p, entry c x p ∂twoTagColumnMeasure S n‖ ≤ K*N) ∧
    (Integrable (entry R y) (twoTagColumnMeasure S n) ∧ ‖∫ p, entry R y p ∂twoTagColumnMeasure S n‖ ≤ K*N) := by
  obtain ⟨δj,hj,jets⟩ := first_jets M hne
  obtain ⟨δf,hf,chart⟩ := GroundCell.exists_twoHole_form_chart M hne
  refine ⟨min δj δf,lt_min hj hf,?_⟩
  intro δ hδ small
  obtain ⟨aj,haj,B,hB,Lj,jet⟩ := jets δ hδ (small.trans (min_le_left ..))
  obtain ⟨af,haf,σ,hσ,D,hD,Lf,forms⟩ := chart δ hδ (small.trans (min_le_right ..))
  obtain ⟨K,hK,form⟩ := forms 1 one_pos
  let a := min aj af
  have hD₀ := zero_le_one.trans hD
  refine ⟨a,lt_min haj haf,σ,hσ,K*D+B,by positivity,max Lj Lf,?_⟩
  intro l hl large Γ n hn g η r hη hr S X Y Q
  let d := twoTagColumnMeasure S n
  let V (p : TwoColumnIndex n) := fun z => Γ.twoHolePotentialIncrement hn g X Y z p.2.2.2
  have h := form l hl ((le_max_right ..).trans large) Γ hn g
  have mass (u : ColumnSpace' S n) (hu : TwoHoleFormDomain X Y (δ/(l:ℝ)) u) (w : Phys × Phys) (hw : ‖w‖≤a) :=
    (h.1 u hu w w (hw.trans (min_le_right ..)) (hw.trans (min_le_right ..))).1
  refine ⟨mass,?_⟩
  intro u v hu hv x y hx hy w hw k entry N
  let z := (x,y)
  let e : Phys := EuclideanSpace.single k 1
  have he : ‖e‖=1 := by simp [e,EuclideanSpace.single,PiLp.norm_single]
  have hz : ‖z‖≤af := (max_le hx.le hy.le).trans (min_le_right ..)
  have h0 : ‖(0:Phys × Phys)‖≤af := by simp [haf.le]
  have ref (f : ColumnSpace' S n) (hd : TwoHoleFormDomain X Y (δ/(l:ℝ)) f) : Q f 0 ≤ D*Q f w :=
    (h.1 f hd 0 w h0 (hw.trans (min_le_right ..))).2
  have smallNorm (f : ColumnSpace' S n) (hd : TwoHoleFormDomain X Y (δ/(l:ℝ)) f) : ‖f‖ ≤ Real.sqrt (Q f w) :=
    (Real.le_sqrt_of_sq_le (mass f hd w hw))
  let N₀ := Real.sqrt (Q u 0)*Real.sqrt (Q v 0)
  have n₀ : N₀ ≤ D*N := sqrt_cross hD₀ (ref u hu) (ref v hv)
  have nm := mul_le_mul (smallNorm u hu) (smallNorm v hv) (norm_nonneg _) (Real.sqrt_nonneg _)
  have jj := jet l hl ((le_max_left ..).trans large) Γ hn g η hη (hr.trans (min_le_left ..)) x y
    (hx.trans_le (min_le_left ..)) (hy.trans_le (min_le_left ..))
  let U := twoHoleSelectedPairIncrement g X Y
  let px := fderiv ℝ (fun z => U z y) x e
  let py := fderiv ℝ (fun z => U x z) y e
  have cross (o ξ : Phys) (vdir : Phys × Phys) (p0 : ℝ) (hd : ‖vdir‖=1) (hp0 : ‖p0‖≤B)
      (reg : ∀ p : TwoColumnIndex n, p ∈ twoHoleSupport X Y (δ/(l:ℝ)) n →
        (restoredVector M l hl Γ.cell.green η o p.2.2.2 ξ) k = iteratedFDeriv ℝ 1 (V p) z (fun _ => vdir)-p0) :
      Integrable (entry o ξ) d ∧ ‖∫ p, entry o ξ p ∂d‖ ≤ (K*D+B)*N := by
    let symbol := fun p : TwoColumnIndex n => (restoredVector M l hl Γ.cell.green η o p.2.2.2 ξ) k
    let raw := fun p : TwoColumnIndex n => iteratedFDeriv ℝ 1 (V p) z (fun _ => vdir)
    obtain ⟨im,est⟩ := h.2 u v hu hv z hz (fun _ => vdir)
    have lev : ‖∫ p, (raw p:ℂ)*(conj (u p)*v p) ∂d‖ ≤ K*N₀ := by simpa only [hd,Finset.prod_const_one,mul_one] using est
    have read : ∀ᵐ p ∂d, u p≠0 → symbol p=raw p-p0 := hu.exterior.mono fun p hp nzu => reg p (not_not.mp (nzu ∘ hp))
    obtain ⟨intg,ineq⟩ := remove_scalar u v symbol raw p0 (K*N₀) read im lev
    refine ⟨intg,?_⟩
    exact ineq.trans ((add_le_add (mul_le_mul_of_nonneg_left n₀ hK)
      (mul_le_mul hp0 nm (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hB)).trans_eq (by ring))
  have convert (f : Phys) : (InnerProductSpace.toDual ℝ Phys) f e = f k := by
    change inner ℝ f (EuclideanSpace.single k 1)=_
    simp [EuclideanSpace.inner_single_right]
  obtain ⟨val,xb,yb⟩ := jj e
  constructor
  · apply cross c x (e,0) px (by simp [Prod.norm_def,he]) (by simpa only [he,mul_one] using xb)
    intro p hp
    exact (convert _).symm.trans (val ⟨p.2.2.2,hp⟩).1
  · apply cross R y (0,e) py (by simp [Prod.norm_def,he]) (by simpa only [he,mul_one] using yb)
    intro p hp
    exact (convert _).symm.trans (val ⟨p.2.2.2,hp⟩).2

end SpectatorSymbol
end ThermalCrystals.Ground
