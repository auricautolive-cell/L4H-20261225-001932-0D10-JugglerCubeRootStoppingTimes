import Juggler.Descent

namespace Juggler.Block188

private theorem checked1 : oddBlock 11 1540097 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1542145 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1544193 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1546241 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1540097 ≤ i) (hi : i < 1548289) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1544193
  ·
    by_cases cut1_2 : i < 1542145
    ·
      exact oddBlockSound 11 1540097 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1542145 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1546241
    ·
      exact oddBlockSound 11 1544193 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1546241 checked4 i (by omega) (by omega)

end Juggler.Block188
