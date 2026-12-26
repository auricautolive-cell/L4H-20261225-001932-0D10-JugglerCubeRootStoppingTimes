import Juggler.Descent

namespace Juggler.Block192

private theorem checked1 : oddBlock 11 1572865 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1574913 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1576961 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1579009 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1572865 ≤ i) (hi : i < 1581057) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1576961
  ·
    by_cases cut1_2 : i < 1574913
    ·
      exact oddBlockSound 11 1572865 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1574913 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1579009
    ·
      exact oddBlockSound 11 1576961 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1579009 checked4 i (by omega) (by omega)

end Juggler.Block192
