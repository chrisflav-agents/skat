// The browser seat of `skat-league play` (see docs/play.md): a player of
// protocol v1 whose messages arrive as Server-Sent Events and whose answers go
// back with POST. The page only displays and sorts; the server says what is
// legal.
"use strict";

const token = new URLSearchParams(location.search).get("token") || "";

// ---------------------------------------------------------------- language

const TEXT = {
  en: {
    quit: "Quit", table: "Table", trick: "Current trick", lastTrick: "Last trick",
    openCards: "The declarer's open cards", yourHand: "Your hand", log: "What happened",
    scores: "Scores (Seeger-Fabian points)", deal: "Deal", total: "Total",
    connecting: "Connecting…", connected: "Connected.", reconnecting: "Connection lost, reconnecting…",
    over: "The session is over. You can close this tab.",
    waiting: "Waiting for the others…", yourTurn: "Your turn.",
    seat: ["forehand", "middlehand", "rearhand"], you: "you",
    bidQ: (min) => `Bid? (at least ${min})`, pass: "Pass", bid: "Bid",
    holdQ: (v) => `Hold ${v}?`, hold: "Hold",
    handQ: (b) => `You won the auction at ${b}. Pick up the skat?`,
    pickUp: "Pick up the skat", playHand: "Play hand",
    discardQ: "Choose two cards to put away (the dashed ones came from the skat).", putAway: "Put away",
    declareQ: (b) => `Announce your game (bid ${b}):`,
    playQ: "Play a card.",
    bids: (p, v) => `${p} bids ${v}.`, passes: (p) => `${p} passes.`, holds: (p) => `${p} holds.`,
    bidsYou: (_, v) => `You bid ${v}.`, passesYou: () => "You pass.", holdsYou: () => "You hold.",
    passedIn: "Everybody passed: the deal is not played.",
    declared: (p, g) => `${p} plays ${g}.`, declaredYou: (_, g) => `You play ${g}.`,
    gameLine: (p, g, b) => `${p} plays ${g}, bid ${b}.`, gameLineYou: (_, g, b) => `You play ${g}, bid ${b}.`,
    won: (p, g, pts, s) => `${p} won ${g} with ${pts} points: ${s > 0 ? "+" : ""}${s}.`,
    lost: (p, g, pts, s) => `${p} lost ${g} with ${pts} points: ${s}.`,
    wonYou: (_, g, pts, s) => `You won ${g} with ${pts} points: +${s}.`,
    lostYou: (_, g, pts, s) => `You lost ${g} with ${pts} points: ${s}.`,
    overbid: " (overbid)",
    newDeal: (n, seat) => `Deal ${n}: you are ${seat}.`,
    unknownRequest: "unsupported request",
    suits: { C: "clubs", S: "spades", H: "hearts", D: "diamonds" },
    ranks: { "7": "seven", "8": "eight", "9": "nine", "10": "ten", J: "jack", Q: "queen", K: "king", A: "ace" },
    kinds: { clubs: "Clubs", spades: "Spades", hearts: "Hearts", diamonds: "Diamonds", grand: "Grand", null: "Null" },
    variants: { "": "", hand: "hand", "hand-schneider": "hand, schneider announced",
      "hand-schwarz": "hand, schwarz announced", ouvert: "ouvert", "hand-ouvert": "hand ouvert" },
  },
  de: {
    quit: "Beenden", table: "Tisch", trick: "Aktueller Stich", lastTrick: "Letzter Stich",
    openCards: "Die offenen Karten des Alleinspielers", yourHand: "Deine Karten", log: "Verlauf",
    scores: "Punkte (Seeger-Fabian)", deal: "Spiel", total: "Summe",
    connecting: "Verbinde…", connected: "Verbunden.", reconnecting: "Verbindung verloren, verbinde neu…",
    over: "Die Sitzung ist zu Ende. Du kannst den Tab schließen.",
    waiting: "Warte auf die anderen…", yourTurn: "Du bist dran.",
    seat: ["Vorhand", "Mittelhand", "Hinterhand"], you: "du",
    bidQ: (min) => `Reizen? (mindestens ${min})`, pass: "Passe", bid: "Reizen",
    holdQ: (v) => `${v} halten?`, hold: "Ja",
    handQ: (b) => `Du hast das Reizen bei ${b} gewonnen. Skat aufnehmen?`,
    pickUp: "Skat aufnehmen", playHand: "Hand spielen",
    discardQ: "Wähle zwei Karten zum Drücken (die gestrichelten kamen aus dem Skat).", putAway: "Drücken",
    declareQ: (b) => `Sag dein Spiel an (gereizt bis ${b}):`,
    playQ: "Spiel eine Karte.",
    bids: (p, v) => `${p} reizt ${v}.`, passes: (p) => `${p} passt.`, holds: (p) => `${p} hält.`,
    bidsYou: (_, v) => `Du reizt ${v}.`, passesYou: () => "Du passt.", holdsYou: () => "Du hältst.",
    passedIn: "Alle haben gepasst: das Spiel wird eingemischt.",
    declared: (p, g) => `${p} spielt ${g}.`, declaredYou: (_, g) => `Du spielst ${g}.`,
    gameLine: (p, g, b) => `${p} spielt ${g}, gereizt bis ${b}.`,
    gameLineYou: (_, g, b) => `Du spielst ${g}, gereizt bis ${b}.`,
    won: (p, g, pts, s) => `${p} gewinnt ${g} mit ${pts} Augen: ${s > 0 ? "+" : ""}${s}.`,
    lost: (p, g, pts, s) => `${p} verliert ${g} mit ${pts} Augen: ${s}.`,
    wonYou: (_, g, pts, s) => `Du gewinnst ${g} mit ${pts} Augen: +${s}.`,
    lostYou: (_, g, pts, s) => `Du verlierst ${g} mit ${pts} Augen: ${s}.`,
    overbid: " (überreizt)",
    newDeal: (n, seat) => `Spiel ${n}: du sitzt in ${seat}.`,
    unknownRequest: "unsupported request",
    suits: { C: "Kreuz", S: "Pik", H: "Herz", D: "Karo" },
    ranks: { "7": "Sieben", "8": "Acht", "9": "Neun", "10": "Zehn", J: "Bube", Q: "Dame", K: "König", A: "Ass" },
    kinds: { clubs: "Kreuz", spades: "Pik", hearts: "Herz", diamonds: "Karo", grand: "Grand", null: "Null" },
    variants: { "": "", hand: "Hand", "hand-schneider": "Hand, Schneider angesagt",
      "hand-schwarz": "Hand, Schwarz angesagt", ouvert: "ouvert", "hand-ouvert": "Hand ouvert" },
  },
};

let lang = (localStorage.getItem("skat-lang") || (navigator.language || "en")).startsWith("de") ? "de" : "en";
const t = (k) => TEXT[lang][k];
// A sentence about the player in `seat`: the second person for yourself.
const say = (k, seat, ...args) => (seat === S.seat ? t(k + "You") : t(k))(name(seat), ...args);

// ---------------------------------------------------------------- state

const S = {
  seat: null, hand: [], players: ["", "", ""], game: null, declarer: null, bid: 0,
  trick: [], trickLeader: null, lastTrick: [], lastLeader: null, open: null,
  pending: null, selected: new Set(), deal: 0, totals: {}, rows: [], over: false,
  log: [], skatCards: [],
};

const $ = (id) => document.getElementById(id);

// ---------------------------------------------------------------- cards

const SUIT_SYMBOL = { C: "♣", S: "♠", H: "♥", D: "♦" };
const SUIT_ORDER = ["C", "S", "H", "D"];
const TRUMP_RANKS = ["A", "10", "K", "Q", "9", "8", "7"];
const NULL_RANKS = ["A", "K", "Q", "J", "10", "9", "8", "7"];
const KIND_SUIT = { clubs: "C", spades: "S", hearts: "H", diamonds: "D" };

const suitOf = (c) => c[0];
const rankOf = (c) => c.slice(1);
const kindOf = (game) => (game || "").split("-")[0];
const variantOf = (game) => (game || "").split("-").slice(1).join("-");

function cardLabel(c) {
  return `${TEXT[lang].suits[suitOf(c)]} ${TEXT[lang].ranks[rankOf(c)]}`;
}

function gameLabel(game) {
  const v = TEXT[lang].variants[variantOf(game)];
  return TEXT[lang].kinds[kindOf(game)] + (v ? ` ${v}` : "");
}

// Display order: jacks, then the trump suit, then the others (suit and grand);
// in null games no jacks of their own and the natural order.
function sortCards(cards) {
  const kind = kindOf(S.game);
  const isNull = kind === "null";
  const trump = KIND_SUIT[kind];
  const key = (c) => {
    const s = suitOf(c), r = rankOf(c);
    if (!isNull && r === "J") return SUIT_ORDER.indexOf(s);
    const suitPos = 1 + (s === trump ? 0 : 1 + SUIT_ORDER.indexOf(s));
    const ranks = isNull ? NULL_RANKS : TRUMP_RANKS;
    return 10 * suitPos + ranks.indexOf(r);
  };
  return [...cards].sort((a, b) => key(a) - key(b));
}

function cardEl(c, tag, who) {
  const el = document.createElement(tag);
  el.className = "card" + (suitOf(c) === "H" || suitOf(c) === "D" ? " red" : "");
  const face = document.createElement("span");
  face.textContent = SUIT_SYMBOL[suitOf(c)] + rankOf(c);
  face.setAttribute("aria-hidden", "true");
  el.append(face);
  el.setAttribute("aria-label", cardLabel(c) + (who ? `, ${who}` : ""));
  if (tag !== "button") el.setAttribute("role", "img");
  if (who) {
    const w = document.createElement("span");
    w.className = "who";
    w.textContent = who;
    w.setAttribute("aria-hidden", "true");
    el.append(w);
  }
  return el;
}

// ---------------------------------------------------------------- rendering

function name(seat) {
  return seat === S.seat ? t("you") : S.players[seat] || `#${seat}`;
}

function showError(msg) {
  const e = $("error");
  e.textContent = msg || "";
  e.hidden = !msg;
}

function addLog(text, cls) {
  const li = document.createElement("li");
  li.textContent = text;
  if (cls) li.className = cls;
  $("log").append(li);
  $("log").scrollTop = $("log").scrollHeight;
}

function renderSeats() {
  const ol = $("seats");
  ol.replaceChildren();
  for (let s = 0; s < 3; s++) {
    const li = document.createElement("li");
    let role = TEXT[lang].seat[s];
    if (S.declarer !== null && S.game) role += S.declarer === s ? " · ★" : "";
    li.textContent = `${name(s)} (${role})`;
    if (s === S.seat) li.classList.add("me");
    ol.append(li);
  }
  $("game").textContent = !S.game ? ""
    : S.bid ? say("gameLine", S.declarer, gameLabel(S.game), S.bid)
    : say("declared", S.declarer, gameLabel(S.game));
}

function renderTrick(id, cards, leader) {
  const ol = $(id);
  ol.replaceChildren();
  cards.forEach((c, i) => {
    const li = document.createElement("li");
    li.append(cardEl(c, "span", leader === null ? "" : name((leader + i) % 3)));
    ol.append(li);
  });
}

function renderOpen() {
  const fig = $("open-figure");
  fig.hidden = !S.open || S.declarer === S.seat;
  const ol = $("open");
  ol.replaceChildren();
  if (!S.open) return;
  for (const c of sortCards(S.open)) {
    const li = document.createElement("li");
    li.append(cardEl(c, "span"));
    ol.append(li);
  }
}

function renderHand() {
  const ol = $("hand");
  ol.replaceChildren();
  const p = S.pending;
  const legal = p && p.type === "play" ? new Set(p.legal) : null;
  const discarding = p && p.type === "discard";
  for (const c of sortCards(S.hand)) {
    const li = document.createElement("li");
    const b = cardEl(c, "button");
    b.type = "button";
    if (legal) {
      b.disabled = !legal.has(c);
      b.addEventListener("click", () => answer({ card: c }));
    } else if (discarding) {
      if (S.skatCards.includes(c)) b.classList.add("from-skat");
      if (S.selected.has(c)) b.classList.add("selected");
      b.setAttribute("aria-pressed", S.selected.has(c) ? "true" : "false");
      b.addEventListener("click", () => {
        if (S.selected.has(c)) S.selected.delete(c);
        else if (S.selected.size < 2) S.selected.add(c);
        renderHand();
        renderPrompt();
        const again = [...$("hand").querySelectorAll("button")].find((x) => x.getAttribute("aria-label") === cardLabel(c));
        if (again) again.focus();
      });
    } else {
      b.disabled = true;
    }
    li.append(b);
    ol.append(li);
  }
}

function button(text, onClick, primary) {
  const b = document.createElement("button");
  b.type = "button";
  b.textContent = text;
  if (primary) b.className = "primary";
  b.addEventListener("click", onClick);
  return b;
}

function renderPrompt() {
  const div = $("prompt");
  div.replaceChildren();
  const p = S.pending;
  if (!p) {
    if (!S.over) {
      const q = document.createElement("p");
      q.textContent = S.seat === null ? "" : t("waiting");
      div.append(q);
    }
    return;
  }
  const q = document.createElement("p");
  div.append(q);
  switch (p.type) {
    case "bid": {
      q.textContent = t("bidQ")(p.min);
      const values = p.values || [p.min];
      values.slice(0, 6).forEach((v, i) => div.append(button(`${v}`, () => answer({ bid: v }), i === 0)));
      if (values.length > 6) {
        const sel = document.createElement("select");
        sel.setAttribute("aria-label", t("bid"));
        for (const v of values.slice(6)) {
          const o = document.createElement("option");
          o.value = o.textContent = v;
          sel.append(o);
        }
        div.append(sel, button(t("bid"), () => answer({ bid: Number(sel.value) })));
      }
      div.append(button(t("pass"), () => answer({ bid: null })));
      break;
    }
    case "hold":
      q.textContent = t("holdQ")(p.value);
      div.append(button(t("hold"), () => answer({ hold: true }), true),
        button(t("pass"), () => answer({ hold: false })));
      break;
    case "hand_game":
      q.textContent = t("handQ")(p.bid);
      div.append(button(t("pickUp"), () => answer({ hand_game: false }), true),
        button(t("playHand"), () => answer({ hand_game: true })));
      break;
    case "discard": {
      q.textContent = t("discardQ");
      const b = button(t("putAway"), () => answer({ discard: [...S.selected] }), true);
      b.disabled = S.selected.size !== 2;
      div.append(b);
      break;
    }
    case "declare":
      q.textContent = t("declareQ")(p.bid);
      for (const g of p.games || []) div.append(button(gameLabel(g), () => answer({ game: g })));
      break;
    case "play":
      q.textContent = t("playQ");
      break;
  }
  const first = div.querySelector("button:not(:disabled)") || $("hand").querySelector("button:not(:disabled)");
  if (first && !div.contains(document.activeElement)) first.focus({ preventScroll: true });
}

function renderScores() {
  const players = Object.keys(S.totals);
  const head = $("scores-head");
  head.replaceChildren();
  for (const h of [t("deal"), ...players.map((p) => (p === "you" ? t("you") : p))]) {
    const th = document.createElement("th");
    th.scope = "col";
    th.textContent = h;
    head.append(th);
  }
  const body = $("scores-body");
  body.replaceChildren();
  for (const row of S.rows) {
    const tr = document.createElement("tr");
    for (const v of [row.deal, ...players.map((p) => row.points[p] ?? "")]) {
      const td = document.createElement("td");
      td.textContent = v;
      tr.append(td);
    }
    body.append(tr);
  }
  const foot = $("scores-total");
  foot.replaceChildren();
  for (const v of [t("total"), ...players.map((p) => S.totals[p])]) {
    const td = document.createElement("td");
    td.textContent = v;
    foot.append(td);
  }
}

function renderAll() {
  document.documentElement.lang = lang;
  for (const el of document.querySelectorAll("[data-t]")) el.textContent = t(el.dataset.t);
  $("lang").textContent = lang === "de" ? "English" : "Deutsch";
  $("lang").lang = lang === "de" ? "en" : "de";
  $("quit").disabled = S.over;
  renderSeats();
  renderTrick("trick", S.trick, S.trickLeader);
  renderTrick("last-trick", S.lastTrick, S.lastLeader);
  renderOpen();
  renderHand();
  renderPrompt();
  renderScores();
}

// ---------------------------------------------------------------- answers

async function post(path, body) {
  const res = await fetch(`${path}?token=${encodeURIComponent(token)}`, {
    method: "POST",
    headers: { "Content-Type": "application/json", "X-Skat-Token": token },
    body: JSON.stringify(body),
    cache: "no-store",
    credentials: "omit",
  });
  if (res.status === 204) return null;
  let msg = `${res.status}`;
  try { msg = (await res.json()).error || msg; } catch (_) { /* not JSON */ }
  return { status: res.status, msg };
}

async function answer(fields) {
  const p = S.pending;
  if (!p) return;
  showError("");
  let err;
  try {
    err = await post("answer", { id: p.id, ...fields });
  } catch (e) {
    showError(String(e));
    return;
  }
  if (err && err.status !== 409) {
    showError(err.msg);
    return;
  }
  // accepted, or answered already (409)
  if (S.pending === p) S.pending = null;
  S.selected.clear();
  renderHand();
  renderPrompt();
  next();
}

// ---------------------------------------------------------------- messages

// Messages are handled one after the other, with pauses after the others'
// moves, so that people can follow the engines.
const queue = [];
let busy = false;

function next() {
  if (busy || S.pending) return;
  const msg = queue.shift();
  if (!msg) return;
  busy = true;
  const pause = handle(msg) || 0;
  setTimeout(() => { busy = false; next(); }, pause);
}

function handle(m) {
  switch (m.type) {
    case "hello":
      post("answer", { id: m.id, protocol: 1, name: "browser", capabilities: ["bidding", "play"],
        games: ["suit", "grand", "null"] }).then((err) => err && err.status !== 409 && showError(err.msg));
      return 0;
    case "start":
      S.seat = m.seat; S.hand = m.hand; S.players = m.players || S.players; S.deal = m.deal || S.deal + 1;
      S.game = null; S.declarer = null; S.bid = 0; S.trick = []; S.trickLeader = null;
      S.lastTrick = []; S.lastLeader = null; S.open = null; S.skatCards = [];
      $("log").replaceChildren();
      addLog(t("newDeal")(S.deal, TEXT[lang].seat[m.seat]));
      renderAll();
      return 300;
    case "event":
      return onEvent(m);
    case "end":
      onEnd(m);
      return 0;
    case "notice":
      addLog(m.text, "notice");
      return 0;
    case "bye":
      S.over = true;
      S.pending = null;
      $("status").textContent = t("over");
      source.close();
      renderAll();
      return 0;
    default:
      if (typeof m.id === "number") return onRequest(m);
      return 0;  // unknown notifications are ignored
  }
}

function onRequest(m) {
  const known = ["bid", "hold", "hand_game", "discard", "declare", "play"];
  if (!known.includes(m.type)) {
    post("answer", { id: m.id, error: t("unknownRequest") });
    return 0;
  }
  S.pending = m;
  S.selected.clear();
  if (m.hand) S.hand = m.hand;
  if (m.type === "discard") S.skatCards = m.skat || [];
  if (m.type === "play") {
    S.bid = m.bid;
    S.trick = m.trick.cards; S.trickLeader = m.trick.leader;
    const last = m.tricks[m.tricks.length - 1];
    if (last) { S.lastTrick = last.cards; S.lastLeader = last.leader; }
  }
  $("status").textContent = t("yourTurn");
  renderAll();
  return 0;
}

function onEvent(m) {
  let pause = 0;
  switch (m.event) {
    case "bid":
      if (m.bid !== null) S.bid = m.bid;
      addLog(m.bid === null ? say("passes", m.bidder) : say("bids", m.bidder, m.bid));
      pause = m.bidder === S.seat ? 0 : 500;
      break;
    case "hold":
      addLog(say(m.hold ? "holds" : "passes", m.listener));
      pause = m.listener === S.seat ? 0 : 500;
      break;
    case "passed_in":
      addLog(t("passedIn"));
      break;
    case "declared":
      S.declarer = m.declarer; S.game = m.game; S.open = m.open;
      addLog(say("declared", m.declarer, gameLabel(m.game)));
      pause = 600;
      break;
    case "played": {
      if (S.trick.length === 3) { S.trick = []; S.trickLeader = null; }
      if (S.trick.length === 0) S.trickLeader = m.player;
      S.trick = [...S.trick, m.card];
      if (m.player === S.seat) S.hand = S.hand.filter((c) => c !== m.card);
      if (S.open && m.player === S.declarer) S.open = S.open.filter((c) => c !== m.card);
      if (S.trick.length === 3) {
        S.lastTrick = S.trick; S.lastLeader = S.trickLeader;
        pause = 1200;
      } else pause = m.player === S.seat ? 150 : 600;
      break;
    }
  }
  $("status").textContent = "";
  renderAll();
  return pause;
}

function onEnd(m) {
  S.pending = null;
  const r = m.result;
  if (r) {
    addLog(say(r.won ? "won" : "lost", r.declarer, gameLabel(r.game), r.declarer_points, r.score) +
      (r.overbid ? t("overbid") : ""), "result");
  }
  const points = {};
  (m.points || [0, 0, 0]).forEach((p, seat) => {
    const who = S.players[seat] || `#${seat}`;
    points[who] = p;
  });
  if (!S.rows.some((row) => row.deal === S.deal)) {
    for (const [who, p] of Object.entries(points)) S.totals[who] = (S.totals[who] || 0) + p;
    S.rows.push({ deal: S.deal, points });
    // the scores survive a reload of the page
    sessionStorage.setItem(`skat-scores-${token}`, JSON.stringify({ rows: S.rows, totals: S.totals }));
  }
  renderAll();
}

// ---------------------------------------------------------------- connection

try {
  const saved = JSON.parse(sessionStorage.getItem(`skat-scores-${token}`) || "null");
  if (saved) { S.rows = saved.rows; S.totals = saved.totals; }
} catch (_) { /* nothing saved */ }

$("status").textContent = t("connecting");
const source = new EventSource(`events?token=${encodeURIComponent(token)}`);
source.addEventListener("open", () => { if (!S.over) $("status").textContent = t("connected"); });
source.addEventListener("error", () => { if (!S.over) $("status").textContent = t("reconnecting"); });
source.addEventListener("message", (e) => {
  let m;
  try { m = JSON.parse(e.data); } catch (_) { return; }
  queue.push(m);
  next();
});

$("quit").addEventListener("click", async () => {
  const err = await post("quit", {}).catch((e) => ({ msg: String(e) }));
  if (err) showError(err.msg);
});
$("lang").addEventListener("click", () => {
  lang = lang === "de" ? "en" : "de";
  localStorage.setItem("skat-lang", lang);
  renderAll();
});

renderAll();
