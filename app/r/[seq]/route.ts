import { NextResponse } from "next/server";
import { guarded, json } from "@/lib/desk";
import { receiptLine } from "@/lib/submitcore";
import { submitStore } from "@/lib/submitenv";

/**
 * A receipt's public link (/r/<seq>, the ledger's link for a file landed from the site, with "#<path>"): the receipt's
 * line in the chain, its submission and, once live, where the file stands (queued, landed with the commit on main,
 * rejected with the reason).
 */
async function get(_req: Request, ctx: { params: Promise<{ seq: string }> }) {
  const store = submitStore();
  if (!store) return json({ error: "submissions_not_enabled" }, 503);
  const seq = Number((await ctx.params).seq);
  if (!Number.isSafeInteger(seq) || seq <= 0) return json({ error: "bad_request" }, 400);
  const [r] = await store.receiptsAfter(seq - 1, 1);
  if (!r || r.seq !== seq) return json({ error: "no_such_receipt" }, 404);
  const sub = (await store.submission(r.submission)) as { receipts?: { seq: number; state?: string; landed?: string; reason?: string }[] } | null;
  const mine = sub?.receipts?.find((x) => x.seq === seq);
  return NextResponse.json({
    seq, line: receiptLine(r), entryHash: r.entryHash, handle: r.handle, path: r.path, receivedAt: r.receivedAt,
    submission: `/api/submissions/${r.submission}`,
    ...(mine?.state ? { state: mine.state, ...(mine.landed ? { landed: mine.landed } : {}), ...(mine.reason ? { reason: mine.reason } : {}) } : {}),
  }, { headers: { "Access-Control-Allow-Origin": "*", "Cache-Control": "public, max-age=30" } });
}
export const GET = (req: Request, ctx: { params: Promise<{ seq: string }> }) => guarded((r) => get(r, ctx))(req);
