import Juggler.Descent

namespace Juggler.Block091

private theorem checked1 : oddBlock 11 745473 = true := by decide +kernel
private theorem checked2 : oddBlock 11 747521 = true := by decide +kernel
private theorem checked3 : oddBlock 11 749569 = true := by decide +kernel
private theorem checked4 : oddBlock 11 751617 = true := by decide +kernel

theorem covered (i : Nat) (lo : 745473 ≤ i) (hi : i < 753665) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 749569
  ·
    by_cases cut1_2 : i < 747521
    ·
      exact oddBlockSound 11 745473 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 747521 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 751617
    ·
      exact oddBlockSound 11 749569 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 751617 checked4 i (by omega) (by omega)

end Juggler.Block091
