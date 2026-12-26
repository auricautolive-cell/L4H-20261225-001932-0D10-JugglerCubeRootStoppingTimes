import Juggler.Descent

namespace Juggler.Block286

private theorem checked1 : oddBlock 11 2342913 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2344961 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2347009 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2349057 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2342913 ≤ i) (hi : i < 2351105) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2347009
  ·
    by_cases cut1_2 : i < 2344961
    ·
      exact oddBlockSound 11 2342913 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2344961 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2349057
    ·
      exact oddBlockSound 11 2347009 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2349057 checked4 i (by omega) (by omega)

end Juggler.Block286
