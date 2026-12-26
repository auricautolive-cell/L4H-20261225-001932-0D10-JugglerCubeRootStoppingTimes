import Juggler.Descent

namespace Juggler.Block161

private theorem checked1 : oddBlock 11 1318913 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1320961 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1323009 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1325057 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1318913 ≤ i) (hi : i < 1327105) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1323009
  ·
    by_cases cut1_2 : i < 1320961
    ·
      exact oddBlockSound 11 1318913 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1320961 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1325057
    ·
      exact oddBlockSound 11 1323009 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1325057 checked4 i (by omega) (by omega)

end Juggler.Block161
