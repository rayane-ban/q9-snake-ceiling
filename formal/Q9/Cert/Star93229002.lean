module

public import Q9.Cert.Star93229002.P0
public import Q9.Cert.Star93229002.P1

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Q9.Cert.Star93229002
open Q9.Enc Q9.Rup

theorem hend : ch7.en = lem.length := by decide +kernel

theorem sound (inS : Nat → Bool) (h : Hyp spec inS) : False :=
  refuteC spec inS h tags lem [ch0, ch1, ch2, ch3, ch4, ch5, ch6, ch7] specok
    (chain_cons rfl c0 (chain_cons rfl c1 (chain_cons rfl c2 (chain_cons rfl c3 (chain_cons rfl c4 (chain_cons rfl c5 (chain_cons rfl c6 (chain_cons rfl c7 (chain_nil hend))))))))) hlast hpos

end Q9.Cert.Star93229002
