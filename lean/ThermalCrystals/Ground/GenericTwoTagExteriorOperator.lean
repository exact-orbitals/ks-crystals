import ThermalCrystals.Ground.GenericTwoTagExteriorHilbert

/-! # The physical spectator multiplier on the exterior energy Hilbert space -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic
open private memH1_of_coeff kin_by_first from ThermalCrystals.Ground.TwoHoleMultiplierIMS

variable {S : Lattice} {n : ℕ} {c R : Cell} {δ : ℝ}

/-- Each spectator derivative in the graph is the actual Fourier H¹ gradient on the
individual ensemble level and both tag spins. -/
theorem twoHoleExteriorGraph_slice (w : twoHoleExteriorGraph S n c R δ) (k : ℕ) (a b : Fin 2) :
    let u := twoHoleSlice (w.val none) k a b
    sectorMemH1 S u ∧ ∀ i j, hardySectorGradient S u i j = twoHoleSlice (w.val (some (i,j))) k a b := by
  intro u
  have coefs i j := ((mem_twoHoleExteriorGraph_iff c R δ w.val).mp w.property).1.2 i j k a b
  have h1 := memH1_of_coeff u (fun i j => twoHoleSlice (w.val (some (i,j))) k a b) coefs
  refine ⟨h1,fun i j => sector_ext_coeff S fun s m => ?_⟩
  exact (sectorCoeff_hardySectorGradient S u h1 i j s m).trans ((coefs i j s m).symm)

/-- The kinetic part of the graph norm sums precisely the spectator kinetic energy with
its physical half factor over all levels and both tagged spins. -/
theorem twoHoleExteriorGraph_kinetic (w : twoHoleExteriorGraph S n c R δ) :
    HasSum (fun k => ∑ a : Fin 2, ∑ b : Fin 2,
      (sectorKin S (twoHoleSlice (w.val none) k a b) (twoHoleSlice (w.val none) k a b)).re)
      ((1/2 : ℝ) * ∑ i : Fin n, ∑ j : Fin 3, ‖w.val (some (i,j))‖^2) := by
  have h := (hasSum_sum (s := Finset.univ) fun i _ => hasSum_sum (s := Finset.univ) fun j _ =>
    hasSum_norm_sq_twoHoleSlice (w.val (some (i,j)))).mul_left (1/2 : ℝ)
  apply h.congr_fun
  intro k
  have row (a b : Fin 2) := twoHoleExteriorGraph_slice w k a b
  let F (a b : Fin 2) (i : Fin n) (j : Fin 3) := ‖twoHoleSlice (w.val (some (i,j))) k a b‖^2
  have each (a b : Fin 2) : (sectorKin S (twoHoleSlice (w.val none) k a b) (twoHoleSlice (w.val none) k a b)).re =
      (1/2:ℝ)*∑ i, ∑ j, F a b i j := by
    rw [kin_by_first (row a b).1 (row a b).1,
      show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,Complex.re_ofReal_mul]
    have norm_re (u : SpaceSpinL2 S n) : (inner ℂ u u).re = ‖u‖^2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) u
    simp only [Complex.re_sum,norm_re,(row a b).2,F]
  have commute : (∑ i, ∑ j, ∑ a, ∑ b, F a b i j) = ∑ a, ∑ b, ∑ i, ∑ j, F a b i j := by
    calc _ = ∑ t : Fin n × Fin 3, ∑ p : Fin 2 × Fin 2, F p.1 p.2 t.1 t.2 := by simp only [Fintype.sum_prod_type]
         _ = ∑ p : Fin 2 × Fin 2, ∑ t : Fin n × Fin 3, F p.1 p.2 t.1 t.2 := Finset.sum_comm
         _ = _ := by simp only [Fintype.sum_prod_type]
  symm
  change (1/2:ℝ) * (∑ i, ∑ j, ∑ a, ∑ b, F a b i j) = _
  simp only [each,←Finset.mul_sum,commute]

private theorem mask_fixed_iff (v : ColumnSpace' S n) : twoHoleMask S n c R δ v = v ↔
    ∀ᵐ p ∂columnMeasure' S n, p ∉ twoHoleSupport c R δ n → v p = 0 := by
  constructor
  · intro hv
    have h := twoHoleMask_coe S n c R δ v
    rw [hv] at h
    filter_upwards [h] with p hp hnot
    simpa [twoHoleSymbol,hnot] using hp
  · intro hz
    apply Lp.ext
    filter_upwards [twoHoleMask_coe S n c R δ v,hz] with p hp h
    by_cases hs : p ∈ twoHoleSupport c R δ n <;> simp [hp,twoHoleSymbol,hs,h]

/-- Every graph vector lies in the accepted two-hole exterior form domain. -/
theorem twoHoleExteriorEmbed_domain (w : twoHoleExteriorGraph S n c R δ) :
    TwoHoleFormDomain c R δ (twoHoleExteriorEmbed S n c R δ w) where
  fermion := ((mem_twoHoleExteriorGraph_iff c R δ w.val).mp w.property).1.1
  memH1 k a b := (twoHoleExteriorGraph_slice w k a b).1
  kin_summable := (twoHoleExteriorGraph_kinetic w).summable
  exterior := (mask_fixed_iff _).mp ((mem_twoHoleExteriorGraph_iff c R δ w.val).mp w.property).2

private def graphMult (g : Rep n) (G : FirstDerivatives S g) : ExteriorTagJet S n →L[ℂ] ExteriorTagJet S n :=
  let ev := fun o => (PiLp.proj 2 (fun _ : Option (Fin n × Fin 3) => ColumnSpace' S n) o :
    ExteriorTagJet S n →L[ℂ] ColumnSpace' S n)
  let M := twoHoleColumnMult S g
  let rows : (o : Option (Fin n × Fin 3)) → ExteriorTagJet S n →L[ℂ] ColumnSpace' S n := fun o =>
    match o with
    | none => M.comp (ev none)
    | some (i,j) => (twoHoleColumnMult S (G.d i j)).comp (ev none) + M.comp (ev (some (i,j)))
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi rows)

/-- The physical spectator multiplier is bounded in the exterior graph norm. Its derivative
is the sum of multiplication by the differentiated symbol and multiplication of the original
derivative. Symmetry preserves the spectator fermionic sector. -/
def twoHoleExteriorMult (g : Rep n) (G : FirstDerivatives S g)
    (symm : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π) = g q) :
    twoHoleExteriorGraph S n c R δ →L[ℂ] twoHoleExteriorGraph S n c R δ :=
  ((graphMult g G).comp (twoHoleExteriorGraph S n c R δ).subtypeL).codRestrict _ fun w => by
    change graphMult g G w.val ∈ twoHoleExteriorGraph S n c R δ
    apply (mem_twoHoleExteriorGraph_iff ..).mpr
    let v := w.val none
    have domain := (twoHoleExteriorEmbed_domain w).mult G symm
    refine ⟨⟨domain.fermion,?_⟩,(mask_fixed_iff _).mpr domain.exterior⟩
    intro i j k a b s m
    let u := twoHoleSlice v k a b
    have row := twoHoleExteriorGraph_slice w k a b
    have h := G.mult_H1 u row.1
    change sectorCoeff S (twoHoleSlice (twoHoleColumnMult S (G.d i j) v +
      twoHoleColumnMult S g (w.val (some (i,j)))) k a b) s m = _
    have add (x y : ColumnSpace' S n) : twoHoleSlice (x+y) k a b = twoHoleSlice x k a b + twoHoleSlice y k a b := (twoHoleSliceCLM S n k a b).map_add x y
    rw [add,twoHoleSlice_mult,twoHoleSlice_mult,←row.2 i j,←h.2 i j]
    change _ = sectorGradFactor S i j m * sectorCoeff S (twoHoleSlice (twoHoleColumnMult S g v) k a b) s m
    rw [twoHoleSlice_mult]
    exact sectorCoeff_hardySectorGradient S _ h.1 i j s m

@[simp] theorem twoHoleExteriorEmbed_mult (g : Rep n) (G : FirstDerivatives S g)
    (symm : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π) = g q) (v : twoHoleExteriorGraph S n c R δ) :
    twoHoleExteriorEmbed S n c R δ (twoHoleExteriorMult g G symm v) =
      twoHoleColumnMult S g (twoHoleExteriorEmbed S n c R δ v) := rfl

end ThermalCrystals.Ground
