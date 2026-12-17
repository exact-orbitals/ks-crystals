import ThermalCrystals.PhysicalSpectatorRankOne

/-! # Exchange of two physical tags

For a ket with a specified mode in one tag, the quadratic form of a
transposition exchanging that tag with a spectator is nonnegative. After
disintegrating both physical coordinates its value is a squared contraction.
-/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace ThermalCrystals.PhysicalSpectator

private theorem exchange_square {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Z) [SFinite μ] [SFinite ν]
    (u : X → ℂ) (f : X → Z → ℂ) :
    let F := fun p : (X × X) × Z =>
      inner ℂ (u p.1.1 * f p.1.2 p.2) (u p.1.2 * f p.1.1 p.2)
    Integrable F ((μ.prod μ).prod ν) →
      (∫ p, F p ∂(μ.prod μ).prod ν) =
        ∫ z, (‖∫ x, conj (u x) * f x z ∂μ‖^2 : ℝ) ∂ν := by
  intro F hi
  rw [integral_prod_symm F hi, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with z
  let a := fun x => conj (u x) * f x z
  have eqn (p : X × X) : F (p,z) = a p.1 * conj (a p.2) := by
    simp only [F, a, RCLike.inner_apply, map_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
    ring
  simp_rw [eqn]
  rw [integral_prod_mul a (fun x => conj (a x)), integral_conj, RCLike.mul_conj]
  push_cast
  rfl

private abbrev Tag := Cell × Fin 2
private abbrev Config (n : ℕ) := Fin n → Tag

/-- Exchange a tag carrying the normalized orbital with any other physical tag.
The right side uses the remaining physical measure, including every spin row. -/
theorem tagInsertion_swap_inner (S : Lattice) (n : ℕ) (j : Fin (n+1))
    (u : Lp ℂ 2 (spaceSpinMeasure S)) (hu : ‖u‖ = 1) (v : SpaceSpinL2 S (n+1)) :
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Tag) j).symm
    let w := tagInsertion S (0 : Fin (n+2)) u hu v
    inner ℂ w (fermionPerm S (Equiv.swap 0 j.succ) w) =
      ∫ z, (‖∫ x, conj (u x) * v (e (x,z)) ∂spaceSpinMeasure S‖^2 : ℝ)
        ∂fermionConfigMeasure S n := by
  intro e w
  let d := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+2) => Tag) 0).symm
  let r : (Tag × Tag) × Config n ≃ᵐ Config (n+2) :=
    (MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl Tag).prodCongr e)).trans d
  let μ := spaceSpinMeasure S
  let ν := fermionConfigMeasure S n
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) j).symm
  have hd := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+2) => μ) 0).symm
  have hr : MeasurePreserving r ((μ.prod μ).prod ν) (fermionConfigMeasure S (n+2)) :=
    hd.comp (((MeasurePreserving.id μ).prod he).comp (measurePreserving_prodAssoc μ μ ν))
  let σ := Equiv.swap (0 : Fin (n+2)) j.succ
  have perm : MeasurePreserving (fun q : Config (n+2) => q ∘ σ)
      (fermionConfigMeasure S (n+2)) (fermionConfigMeasure S (n+2)) :=
    measurePreserving_arrowCongr' (fun _ => μ) (fun _ => μ) σ.symm (MeasurableEquiv.refl _)
      (fun _ => MeasurePreserving.id _)
  have formula := tagInsertion_ae S (0 : Fin (n+2)) u hu v
  let F (q : Config (n+2)) := inner ℂ (w q) (fermionPerm S σ w q)
  let G (p : (Tag × Tag) × Config n) :=
    inner ℂ (u p.1.1 * v (e (p.1.2,p.2))) (u p.1.2 * v (e (p.1.1,p.2)))
  have repr : (F ∘ r) =ᵐ[(μ.prod μ).prod ν] G := by
    filter_upwards [hr.quasiMeasurePreserving.ae (fermionPerm_apply_ae σ w),
      hr.quasiMeasurePreserving.ae formula, (perm.comp hr).quasiMeasurePreserving.ae formula]
      with p hp hu₁ hu₂
    have first (a : Tag) (b : Config (n+1)) : d (a,b) 0 = a := by
      simp [d, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have tail (a : Tag) (b : Config (n+1)) (k : Fin (n+1)) : d (a,b) k.succ = b k := by
      simp [d, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have first' (a : Tag) (b : Config n) : e (a,b) j = a := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have tail' (a : Tag) (b : Config n) (k : Fin n) : e (a,b) (j.succAbove k) = b k := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have r0 : r p 0 = p.1.1 := first _ _
    have r1 : r p j.succ = p.1.2 := (tail _ _ j).trans (first' _ _)
    have rt : r p ∘ Fin.succ = e (p.1.2,p.2) := funext (tail _ _)
    have sw : (r p ∘ σ) ∘ Fin.succ = e (p.1.1,p.2) := by
      funext k
      by_cases h : k = j
      · subst k
        simp [Function.comp_apply, σ, r0, first']
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
        have ne := Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero (j.succAbove k))
          (Fin.succ_injective _ |>.ne (Fin.succAbove_ne j k))
        change r p (σ (j.succAbove k).succ) = _
        rw [show σ (j.succAbove k).succ = (j.succAbove k).succ from ne]
        calc
          _ = e (p.1.2,p.2) (j.succAbove k) := tail _ _ _
          _ = p.2 k := tail' _ _ _
          _ = _ := (tail' _ _ _).symm
    change w (r p) = u (r p 0) * v (r p ∘ Fin.succ) at hu₁
    change w (r p ∘ σ) = u (r p (σ 0)) * v ((r p ∘ σ) ∘ Fin.succ) at hu₂
    change fermionPerm S σ w (r p) = w (r p ∘ σ) at hp
    change inner ℂ (w (r p)) (fermionPerm S σ w (r p)) = _
    rw [hp, hu₁, hu₂, r0, rt, sw, show σ 0 = j.succ from Equiv.swap_apply_left .., r1]
  have physical : Integrable F (fermionConfigMeasure S (n+2)) := L2.integrable_inner w (fermionPerm S σ w)
  have hi := hr.integrable_comp_of_integrable physical
  change (∫ q, F q ∂fermionConfigMeasure S (n+2)) = _
  calc
    _ = ∫ p, (F ∘ r) p ∂(μ.prod μ).prod ν := (hr.integral_comp' F).symm
    _ = ∫ p, G p ∂(μ.prod μ).prod ν := integral_congr_ae repr
    _ = _ := exchange_square μ ν u (fun x z => v (e (x,z))) (hi.congr repr)

end ThermalCrystals.PhysicalSpectator
