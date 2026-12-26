import Juggler.Descent

namespace Juggler.Block207

private theorem checked1 : oddBlock 11 1695745 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1697793 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1699841 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1701889 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1695745 ≤ i) (hi : i < 1703937) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1699841
  ·
    by_cases cut1_2 : i < 1697793
    ·
      exact oddBlockSound 11 1695745 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1697793 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1701889
    ·
      exact oddBlockSound 11 1699841 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1701889 checked4 i (by omega) (by omega)

end Juggler.Block207
