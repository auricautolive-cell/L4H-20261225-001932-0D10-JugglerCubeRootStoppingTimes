import Juggler.Descent

namespace Juggler.Block278

private theorem checked1 : oddBlock 11 2277377 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2279425 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2281473 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2283521 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2277377 ≤ i) (hi : i < 2285569) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2281473
  ·
    by_cases cut1_2 : i < 2279425
    ·
      exact oddBlockSound 11 2277377 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2279425 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2283521
    ·
      exact oddBlockSound 11 2281473 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2283521 checked4 i (by omega) (by omega)

end Juggler.Block278
