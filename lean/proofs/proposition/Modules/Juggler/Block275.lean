import Juggler.Descent

namespace Juggler.Block275

private theorem checked1 : oddBlock 11 2252801 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2254849 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2256897 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2258945 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2252801 ≤ i) (hi : i < 2260993) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2256897
  ·
    by_cases cut1_2 : i < 2254849
    ·
      exact oddBlockSound 11 2252801 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2254849 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2258945
    ·
      exact oddBlockSound 11 2256897 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2258945 checked4 i (by omega) (by omega)

end Juggler.Block275
