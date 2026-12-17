import ThermalCrystals.Ground.G2TopTaylorSplit
import ThermalCrystals.Ground.G1PhysicalSubcritical

/-! # Project the Taylor split using only the raw physical sphere integral -/

noncomputable section
open MeasureTheory Metric

namespace ThermalCrystals.Ground

private theorem g2_top_ang_sum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ι : Type*} (k : SphIdx) (r : ℝ) (s : Finset ι) (f : ι → Phys → H)
    (hc : ∀ i, Continuous (fun θ : sphere (0 : Phys) 1 => f i (r • (θ : Phys)))) :
    angCoeff k (fun x => ∑ i ∈ s, f i x) r = ∑ i ∈ s, angCoeff k (f i) r := by
  unfold angCoeff
  simp_rw [Finset.smul_sum]
  exact integral_finsetSum s (f := fun i (θ : sphere (0 : Phys) 1) =>
    Yk k θ • f i (r • (θ : Phys))) fun i _ => integrable_Yk_smul k
    ((hc i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

/-- Subtract the continuous polynomial on the sphere before projecting.
This supplies integrability of the literal remainder even when it was
not known separately. -/
private theorem g2_top_ang_split {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (k : SphIdx) (r : ℝ) (J : H →L[ℂ] H) (f rem P : Phys → H)
    (hf : Integrable (fun θ : sphere (0 : Phys) 1 => f (r • (θ : Phys))) sphMeasure)
    (hc : Continuous (fun θ : sphere (0 : Phys) 1 => P (r • (θ : Phys))))
    (hs : ∀ θ : sphere (0 : Phys) 1, J (f (r • (θ : Phys))) =
      rem (r • (θ : Phys)) + P (r • (θ : Phys))) :
    Integrable (fun θ : sphere (0 : Phys) 1 => rem (r • (θ : Phys))) sphMeasure ∧
    J (angCoeff k f r) = angCoeff k rem r + angCoeff k P r := by
  have hP : Integrable (fun θ : sphere (0 : Phys) 1 => P (r • (θ : Phys))) sphMeasure :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrem : Integrable (fun θ : sphere (0 : Phys) 1 => rem (r • (θ : Phys))) sphMeasure :=
    ((J.integrable_comp hf).sub hP).congr (ae_of_all _ fun θ => sub_eq_iff_eq_add.mpr (hs θ))
  refine ⟨hrem, ?_⟩
  rw [← angCoeff_add k (u := rem) (v := P) hrem hP]
  unfold angCoeff
  rw [← J.integral_comp_comm (integrable_Yk_smul k hf)]
  apply integral_congr_ae
  filter_upwards with θ
  rw [J.map_smul_of_tower, hs θ]

namespace GroundCell
open PhysicalBoundary Transport GateKinetic SpectatorSymbol
open private g1_subcritical_gaugedBand g1_sphere_gaugedBand_continuous
  from ThermalCrystals.Ground.G1PhysicalSubcritical

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "ncol" => M.q * l ^ 3 - 2
local notation "K" => ColumnSpace' S ncol

/-- All lower orders vanish. Exactly the monomials of degree d-e survive
in the Taylor polynomial paired with band e. -/
theorem g2_top_project_split (hN : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative S E.cell.green)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c R : Phys) (Z ζ oB : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (d : ℕ) (a : Fin (2 * d + 1)) (y : Phys) {r : ℝ} (hr : 0 < r)
    (hx : ∀ θ : sphere (0 : Phys) 1, ‖greenProjection S (r • (θ : Phys))‖ ≤ (δ/2) / (l : ℝ))
    (hcoeff : ∀ j ≤ d, ∀ ι, BddSymbol
      (g1CartesianCoeff (fun u => E.firstTagSymbol hN g c R (δ/2) u y) j ι)) :
    let f := fun x => E.twoHoleBMultiplier hN g c R (δ/2) x y (E.twoHoleGaugedColumn hN c R ζ (x,y))
    let rem := fun x => E.g2TopRemainder hN g η c R Z ζ oB δ d (x,y)
    let P := E.g2TopMonomial hN g c R ζ δ y
    Integrable (fun θ : sphere (0 : Phys) 1 => f (r • (θ : Phys))) sphMeasure →
    Integrable (fun θ : sphere (0 : Phys) 1 => rem (r • (θ : Phys))) sphMeasure ∧
    E.twoHolePhysicalSmoothMask c R (8 * δ) (angCoeff ⟨d,a⟩ f r) =
      angCoeff ⟨d,a⟩ rem r + ∑ e ∈ Finset.range d, ∑ ι : Fin (d-e) → Fin 3,
        angCoeff ⟨d,a⟩ (P e (d-e) ι) r := by
  intro f rem P hf
  let J := E.twoHolePhysicalSmoothMask c R (8 * δ)
  let k : SphIdx := ⟨d,a⟩
  let b := fun u => E.firstTagSymbol hN g c R (δ/2) u y
  let A (j : ℕ) (ι : Fin j → Fin 3) := J.comp (spectatorMul' S ncol (g1CartesianCoeff b j ι))
  let Q (e j : ℕ) (x : Phys) := ∑ ι : Fin j → Fin 3, P e j ι x
  let L (e : ℕ) (x : Phys) := ∑ j ∈ Finset.range (d-e+1), Q e j x
  let V (x : Phys) := ∑ e ∈ Finset.range d, L e x
  let ray := fun θ : sphere (0 : Phys) 1 => r • (θ : Phys)
  have hP (e j : ℕ) (ι : Fin j → Fin 3) : Continuous (fun θ => P e j ι (ray θ)) := by
    have hray : Continuous ray := continuous_subtype_val.const_smul r
    exact ((continuous_peval (monoPoly ι)).comp hray).smul
      ((A j ι).continuous.comp (g1_sphere_gaugedBand_continuous E hN c R ζ e y hr))
  have hQ (e j : ℕ) : Continuous (fun θ => Q e j (ray θ)) := by
    unfold Q
    exact continuous_finsetSum _ (fun ι _ => hP e j ι)
  have hL (e : ℕ) : Continuous (fun θ => L e (ray θ)) := by
    unfold L
    exact continuous_finsetSum _ (fun j _ => hQ e j)
  have hV : Continuous (fun θ => V (ray θ)) := by
    unfold V
    exact continuous_finsetSum _ (fun e _ => hL e)
  obtain ⟨hrem,hproj⟩ := g2_top_ang_split k r J f rem V hf hV
    (fun θ => E.g2_top_taylor_split hN g η hη c R Z ζ oB hδ d (ray θ) y (hx θ) hcoeff)
  refine ⟨hrem, hproj.trans ?_⟩
  have hv : angCoeff k V r = ∑ e ∈ Finset.range d, angCoeff k (L e) r :=
    g2_top_ang_sum k r (Finset.range d) L hL
  rw [hv]
  refine congrArg (angCoeff k rem r + ·) (Finset.sum_congr rfl fun e he => ?_)
  have hlower : angCoeff k (L e) r =
      ∑ j ∈ Finset.range (d-e+1), angCoeff k (Q e j) r :=
    g2_top_ang_sum k r (Finset.range (d-e+1)) (Q e) (hQ e)
  have hmono (j : ℕ) : angCoeff k (Q e j) r =
      ∑ ι : Fin j → Fin 3, angCoeff k (P e j ι) r :=
    g2_top_ang_sum k r Finset.univ (P e j) (hP e j)
  have hzero : (∑ j ∈ Finset.range (d-e), angCoeff k (Q e j) r) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [hmono]
    refine Finset.sum_eq_zero fun ι _ => ?_
    have hsmall : j + e < k.1 := by
      change j + e < d
      have := Finset.mem_range.mp hj
      omega
    exact g1_subcritical_gaugedBand E hN c R ζ (d := e) (monoPoly ι) (monoPoly_isHomogeneous ι)
      (A j ι) k hsmall y hr
  rw [hlower, Finset.sum_range_succ, hzero, zero_add, hmono]

end GroundCell
end ThermalCrystals.Ground
