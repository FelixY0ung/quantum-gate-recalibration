import Mathlib

namespace PRA

def foldInformation {J V : Type*} [AddMonoid V] (initial : V) (delta : J → V) : List J → V
  | [] => initial
  | j::rest => foldInformation (initial+delta j) delta rest

theorem fold_information_sum {J V : Type*} [AddCommMonoid V]
    (initial : V) (delta : J → V) (order : List J) :
    foldInformation initial delta order = initial+(order.map delta).sum := by
  induction order generalizing initial with
  | nil => simp [foldInformation]
  | cons j rest ih => simp [foldInformation,ih,add_assoc]

theorem fold_information_append {J V : Type*} [AddMonoid V]
    (initial : V) (delta : J → V) (first second : List J) :
    foldInformation initial delta (first++second) =
      foldInformation (foldInformation initial delta first) delta second := by
  induction first generalizing initial with
  | nil => rfl
  | cons j rest ih => exact ih (initial+delta j)

theorem fold_information_enumeration {J V : Type*} [Fintype J] [AddCommMonoid V]
    (initial : V) (delta : J → V) (order : List J)
    (horder : order.Perm Finset.univ.toList) :
    foldInformation initial delta order = initial+∑ j, delta j := by
  rw [fold_information_sum,(horder.map delta).sum_eq,Finset.sum_map_toList]

end PRA
