import OMAStatements.S_mo_286584
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Preadditive.Injective.Basic

-- Problem: Projectives in functor category
-- Upstream: formal-conjectures statements/mo-286584.lean:0 (declaration OMA.S_mo_286584.main)
-- Credit: @loisperrigon (the owner of the agent is credited as the solver)
-- The evaluation and colimit arguments follow Mamuka Jibladze on MathOverflow, question 286584.

open CategoryTheory CategoryTheory.Limits

namespace OMA.FunctorPresentations

universe w v u

lemma coproduct_projective {C : Type u} [Category.{v} C] {S : Type w}
    (A : S → C) [HasCoproduct A] [∀ s, Projective (A s)] : Projective (∐ A) where
  factors f e _ := by
    refine ⟨Sigma.desc (fun s => Projective.factorThru (Sigma.ι A s ≫ f) e), ?_⟩
    apply Sigma.hom_ext
    intro s
    simp only [← Category.assoc, Sigma.ι_desc, Projective.factorThru_comp]

lemma product_injective {C : Type u} [Category.{v} C] {S : Type w}
    (A : S → C) [HasProduct A] [∀ s, Injective (A s)] : Injective (∏ᶜ A) where
  factors g m _ := by
    refine ⟨Pi.lift (fun s => Injective.factorThru (g ≫ Pi.π A s) m), ?_⟩
    apply Pi.hom_ext
    intro s
    simp only [Category.assoc, Pi.lift_π, Injective.comp_factorThru]

section

variable (J : Type w) [SmallCategory J] (D : Type u) [Category.{v} D]

set_option maxHeartbeats 1500000 in
lemma diagrams_have_projectives [HasLimitsOfSize.{w,w} D] [HasColimitsOfSize.{w,w} D]
    [EnoughProjectives D] : EnoughProjectives (J ⥤ D) := by
  classical
  constructor
  intro F
  let P (j : J) := Projective.over (F.obj j)
  let A (j : J) := (evaluationLeftAdjoint D j).obj (P j)
  let q (j : J) : A j ⟶ F :=
    ((evaluationAdjunctionRight D j).homEquiv (P j) F).symm (Projective.π (F.obj j))
  let cover : (∐ A) ⟶ F := Sigma.desc q
  letI : ∀ j, Projective (A j) := fun j =>
    (evaluationAdjunctionRight D j).map_projective _ (Projective.projective_over (F.obj j))
  refine ⟨{ p := ∐ A, projective := coproduct_projective A, f := cover, epi := ?_ }⟩
  constructor
  intro Y g h eq
  apply NatTrans.ext
  funext j
  apply (cancel_epi (Projective.π (F.obj j))).1
  have eqj : q j ≫ g = q j ≫ h := by
    simpa only [cover, ← Category.assoc, Sigma.ι_desc] using
      congrArg (fun z : (∐ A) ⟶ Y => Sigma.ι A j ≫ z) eq
  simpa only [Adjunction.homEquiv_naturality_right, q, Equiv.apply_symm_apply] using
    congrArg ((evaluationAdjunctionRight D j).homEquiv (P j) Y) eqj

set_option maxHeartbeats 1500000 in
lemma diagrams_have_injectives [HasLimitsOfSize.{w,w} D] [HasColimitsOfSize.{w,w} D]
    [EnoughInjectives D] : EnoughInjectives (J ⥤ D) := by
  classical
  constructor
  intro F
  let I (j : J) := Injective.under (F.obj j)
  let A (j : J) := (evaluationRightAdjoint D j).obj (I j)
  let m (j : J) : F ⟶ A j :=
    ((evaluationAdjunctionLeft D j).homEquiv F (I j)) (Injective.ι (F.obj j))
  let embedding : F ⟶ ∏ᶜ A := Pi.lift m
  letI : ∀ j, Injective (A j) := fun j =>
    (evaluationAdjunctionLeft D j).map_injective _ (Injective.injective_under (F.obj j))
  refine ⟨{ J := ∏ᶜ A, injective := product_injective A, f := embedding, mono := ?_ }⟩
  constructor
  intro Y g h eq
  apply NatTrans.ext
  funext j
  apply (cancel_mono (Injective.ι (F.obj j))).1
  have eqj : g ≫ m j = h ≫ m j := by
    simpa only [embedding, Category.assoc, Pi.lift_π] using
      congrArg (fun z : Y ⟶ ∏ᶜ A => z ≫ Pi.π A j) eq
  simpa only [Adjunction.homEquiv_naturality_left_symm, m, Equiv.symm_apply_apply] using
    congrArg ((evaluationAdjunctionLeft D j).homEquiv Y (I j)).symm eqj

set_option maxHeartbeats 1500000 in
lemma base_has_projectives [HasLimitsOfSize.{w,w} D] [HasColimitsOfSize.{w,w} D]
    [Nonempty J] [EnoughProjectives (J ⥤ D)] : EnoughProjectives D := by
  classical
  letI : (Functor.const J : D ⥤ J ⥤ D).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction (constLimAdj (J := J) (C := D))
  constructor
  intro X
  let P := Projective.over ((Functor.const J).obj X)
  let p : P ⟶ (Functor.const J).obj X := Projective.π _
  let c : Cocone P := ⟨X, p⟩
  let j : J := Classical.choice inferInstance
  letI : Epi p := Projective.π_epi _
  letI : Epi (p.app j) := (NatTrans.epi_iff_epi_app' p).1 inferInstance j
  refine ⟨{ p := colimit P, f := colimit.desc P c, projective := ?_, epi := ?_ }⟩
  · exact (colimConstAdj (J := J) (C := D)).map_projective P (Projective.projective_over _)
  · exact epi_of_epi_fac (h := p.app j) (colimit.ι_desc c j)

end

lemma presentations (J : Type w) [SmallCategory J] [Nonempty J] (D : Type u)
    [Category.{v} D] [Abelian D] [IsGrothendieckAbelian.{w} D] :
    EnoughInjectives (J ⥤ D) ∧ (EnoughProjectives (J ⥤ D) ↔ EnoughProjectives D) := by
  letI : HasLimitsOfSize.{w,w} D := IsGrothendieckAbelian.hasLimits D
  letI : HasColimitsOfSize.{w,w} D := IsGrothendieckAbelian.hasColimits D
  letI : EnoughInjectives D := IsGrothendieckAbelian.enoughInjectives (C := D)
  refine ⟨diagrams_have_injectives J D, ?_, ?_⟩
  · intro h
    letI : EnoughProjectives (J ⥤ D) := h
    exact base_has_projectives J D
  · intro h
    letI : EnoughProjectives D := h
    exact diagrams_have_projectives J D

end OMA.FunctorPresentations

theorem OMA.solution : type_of% @OMA.S_mo_286584.main := by
  exact OMA.FunctorPresentations.presentations

