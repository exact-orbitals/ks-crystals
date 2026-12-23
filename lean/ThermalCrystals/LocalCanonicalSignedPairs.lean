module

public import ThermalCrystals.SlaterMarginals
public import ThermalCrystals.SlaterPotentialTrace

/-! The interaction energy of a mixture of determinants for a pair potential `V ≥ -C`. It is at
most that of the product of the densities plus `C q / 2`, where `q` is the number of electrons. -/

@[expose] public noncomputable section
open MeasureTheory Finset Set
namespace ThermalCrystals.CanonicalOccupations

/-- The pair density of the mixture is continuous, and its integral is `q (q - 1)`. -/
theorem PauliLaw.ordered_pair_mass {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {s : ι → ℝ} (P : PauliLaw s (n+2)) (S : Lattice) (u : ι → Cell → ℝ)
    (hc : ∀ i, Continuous (u i)) (ho : ∀ I, 0<P.prob I → ∀ i j : I,
      (∫ θ, u i θ*u j θ ∂cellMeasure S) = if i=j then 1 else 0) :
    let μ := cellMeasure S
    let B := fun z : Cell × Cell => moment P.prob (fun I => occupiedPair μ u n I z.1 z.2)
    Continuous B ∧ (∫ z, B z ∂μ.prod μ) = (n+2:ℝ)*(n+1) := by
  classical
  intro μ B
  let N : ℝ := (n+2:ℝ)*(n+1)
  let v := fun I (z : Cell × Cell) => P.prob I * occupiedPair μ u n I z.1 z.2
  have hi (I) : Continuous (v I) ∧ (∫ z, v I z ∂μ.prod μ) = P.prob I*N := by
    by_cases pos : 0<P.prob I
    case neg =>
      have zero := le_antisymm (le_of_not_gt pos) (P.nonneg I)
      simp [v,zero,continuous_const]
    have size : I.card = n+2 := by by_contra ne; exact (ne_of_gt pos) (P.sector I ne)
    let E := (Fintype.equivFinOfCardEq (show Fintype.card (↥I) = n+2 by simpa using size)).symm
    let f := fun j : Fin (n+2) => u (E j)
    have hf i : MemLp (f i) 2 μ := (hc _).memLp_of_hasCompactSupport (.of_compactSpace _)
    have orth i j : (∫ θ, f i θ*f j θ ∂μ) = if i=j then 1 else 0 := by simpa [f] using ho I pos (E i) (E j)
    let F := fun x y => ∫ z : Fin n → Cell, boxSlater f (Fin.cons x (Fin.cons y z))^2 ∂Measure.pi (fun _ => μ)
    have eqn x y : occupiedPair μ u n I x y = N*F x y := by rw [occupiedPair,dite_eq_left size]; rfl
    have density x y := boxSlater_pair_density_identity μ f hf orth x y
    have cf (i) : Continuous (f i) := hc _
    have cv : Continuous (v I) := by
      have rep (z : Cell × Cell) : v I z = P.prob I *
          ((∑ i, f i z.1^2)*(∑ i, f i z.2^2)-(∑ i, f i z.1*f i z.2)^2) := by
        change P.prob I * _ = _
        rw [eqn]
        exact congrArg (P.prob I * ·) (density z.1 z.2)
      simp_rw [funext rep]
      fun_prop
    refine ⟨cv,?_⟩
    rw [integral_prod _ (cv.integrable_of_hasCompactSupport (.of_compactSpace _))]
    change (∫ x, ∫ y, P.prob I*occupiedPair μ u n I x y ∂μ ∂μ) = _
    simp_rw [eqn,integral_const_mul]
    rw [show (∫ x, ∫ y, F x y ∂μ ∂μ) = 1 from Interacting.slater_two_total μ f hf orth,mul_one]
  have b : B = fun z => ∑ I, v I z := rfl
  rw [b]
  refine ⟨continuous_finsetSum univ fun I _ => (hi I).1,?_⟩
  rw [integral_finsetSum univ fun I _ => (hi I).1.integrable_of_hasCompactSupport (.of_compactSpace _)]
  simp_rw [(hi _).2]
  have one : ∑ I, P.prob I=1 := by simpa [moment] using P.mass
  rw [← sum_mul,one,one_mul]

/-- If the pair density is at most the product of the densities and has integral `q (q - 1)`, and
`V ≥ -C`, then the interaction energy is at most that of the product of the densities plus `C q /
2`. -/
theorem signed_pair_energy {q : ℝ} (S : Lattice) (ρ : Cell → ℝ) (B V : Cell × Cell → ℝ)
    (C : ℝ) (hρ : Continuous ρ) (hB : Continuous B) (mass : (∫ θ, ρ θ ∂cellMeasure S) = q)
    (pairs : (∫ z, B z ∂(cellMeasure S).prod (cellMeasure S)) = q*(q-1))
    (bound : ∀ z, B z ≤ ρ z.1*ρ z.2)
    (hV : Integrable V ((cellMeasure S).prod (cellMeasure S)))
    (floor : ∀ᵐ z ∂(cellMeasure S).prod (cellMeasure S), -C ≤ V z) :
    (∫ z, V z*B z ∂(cellMeasure S).prod (cellMeasure S))/2 ≤
      (∫ z, V z*(ρ z.1*ρ z.2) ∂(cellMeasure S).prod (cellMeasure S))/2 + C*q/2 := by
  let μ := cellMeasure S
  let D := fun z : Cell × Cell => ρ z.1*ρ z.2
  have hd : Continuous D := (hρ.comp continuous_fst).mul (hρ.comp continuous_snd)
  have integr {f : Cell × Cell → ℝ} (hf : Continuous f) : Integrable (fun z => V z*f z) (μ.prod μ) :=
    hV.mul_bdd hf.aestronglyMeasurable (ae_of_all _ fun z => (⟨f,hf⟩ : C(Cell × Cell,ℝ)).norm_coe_le_norm z)
  have id : Integrable D (μ.prod μ) := hd.integrable_of_hasCompactSupport (.of_compactSpace _)
  have ib : Integrable B (μ.prod μ) := hB.integrable_of_hasCompactSupport (.of_compactSpace _)
  have diff : Integrable (fun z => D z-B z) (μ.prod μ) := id.sub ib
  have cost : Integrable (fun z => C*(D z-B z)) (μ.prod μ) := diff.const_mul C
  have inequality : (∫ z, V z*B z ∂μ.prod μ) ≤ ∫ z, V z*D z + C*(D z-B z) ∂μ.prod μ := by
    apply integral_mono_ae (integr hB) ((integr hd).add cost)
    filter_upwards [floor] with z hz
    change V z*B z ≤ V z*D z + C*(D z-B z)
    have db : 0 ≤ D z-B z := sub_nonneg.mpr (bound z)
    nlinarith [mul_nonneg (show 0 ≤ V z+C by linarith) db]
  have dm : (∫ z, D z ∂μ.prod μ) = q*q := (integral_prod_mul ρ ρ).trans (by rw [mass])
  rw [integral_add (integr hd) cost,integral_const_mul,integral_sub id ib,dm,pairs] at inequality
  change (∫ z, V z*B z ∂μ.prod μ)/2 ≤ (∫ z, V z*D z ∂μ.prod μ)/2 + C*q/2
  nlinarith

end ThermalCrystals.CanonicalOccupations
