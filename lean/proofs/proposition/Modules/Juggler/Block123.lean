import Juggler.Descent

namespace Juggler.Block123

private theorem checked1 : oddBlock 11 1007617 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1009665 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1011713 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1013761 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1007617 ≤ i) (hi : i < 1015809) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1011713
  ·
    by_cases cut1_2 : i < 1009665
    ·
      exact oddBlockSound 11 1007617 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1009665 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1013761
    ·
      exact oddBlockSound 11 1011713 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1013761 checked4 i (by omega) (by omega)

end Juggler.Block123
