import Juggler.Descent

namespace Juggler.Block193

private theorem checked1 : oddBlock 11 1581057 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1583105 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1585153 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1587201 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1581057 ≤ i) (hi : i < 1589249) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1585153
  ·
    by_cases cut1_2 : i < 1583105
    ·
      exact oddBlockSound 11 1581057 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1583105 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1587201
    ·
      exact oddBlockSound 11 1585153 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1587201 checked4 i (by omega) (by omega)

end Juggler.Block193
