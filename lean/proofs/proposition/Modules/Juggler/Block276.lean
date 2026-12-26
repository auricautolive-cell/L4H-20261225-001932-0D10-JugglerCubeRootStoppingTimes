import Juggler.Descent

namespace Juggler.Block276

private theorem checked1 : oddBlock 11 2260993 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2263041 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2265089 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2267137 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2260993 ≤ i) (hi : i < 2269185) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2265089
  ·
    by_cases cut1_2 : i < 2263041
    ·
      exact oddBlockSound 11 2260993 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2263041 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2267137
    ·
      exact oddBlockSound 11 2265089 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2267137 checked4 i (by omega) (by omega)

end Juggler.Block276
