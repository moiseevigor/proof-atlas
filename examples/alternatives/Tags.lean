theorem tagCapacity (observed registry : List Nat)
    (distinct : observed.Nodup) (registered : observed ⊆ registry) :
    observed.length ≤ registry.length :=
  List.Nodup.length_le_of_subset distinct registered
