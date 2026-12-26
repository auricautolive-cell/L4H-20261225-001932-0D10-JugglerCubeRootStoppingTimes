import Juggler.Descent

namespace Juggler.Block104

private theorem checked1 : oddBlock 11 851969 = true := by decide +kernel
private theorem checked2 : oddBlock 11 854017 = true := by decide +kernel
private theorem checked3 : oddBlock 11 856065 = true := by decide +kernel
private theorem checked4 : oddBlock 11 858113 = true := by decide +kernel

theorem covered (i : Nat) (lo : 851969 ≤ i) (hi : i < 860161) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 856065
  ·
    by_cases cut1_2 : i < 854017
    ·
      exact oddBlockSound 11 851969 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 854017 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 858113
    ·
      exact oddBlockSound 11 856065 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 858113 checked4 i (by omega) (by omega)

end Juggler.Block104
