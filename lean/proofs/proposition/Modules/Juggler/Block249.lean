import Juggler.Descent

namespace Juggler.Block249

private theorem checked1 : oddBlock 11 2039809 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2041857 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2043905 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2045953 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2039809 ≤ i) (hi : i < 2048001) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2043905
  ·
    by_cases cut1_2 : i < 2041857
    ·
      exact oddBlockSound 11 2039809 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2041857 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2045953
    ·
      exact oddBlockSound 11 2043905 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2045953 checked4 i (by omega) (by omega)

end Juggler.Block249
