import Juggler.Descent

namespace Juggler.Block337

private theorem checked1 : oddBlock 11 2760705 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2762753 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2764801 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2766849 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2760705 ≤ i) (hi : i < 2768897) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2764801
  ·
    by_cases cut1_2 : i < 2762753
    ·
      exact oddBlockSound 11 2760705 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2762753 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2766849
    ·
      exact oddBlockSound 11 2764801 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2766849 checked4 i (by omega) (by omega)

end Juggler.Block337
